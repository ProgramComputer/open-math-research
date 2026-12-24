/* Independent enclosure of one ordered triple on q0+q1+q2=3/2,
   using a quadtree in the first two coordinates. */
#include <array>
#include <algorithm>
#include <cassert>
#include <iostream>
using I = __int128;
using T = std::array<I,3>;
constexpr I one = I(1)<<38;
constexpr I sum = 3*one/2;
constexpr I slices = 96;
I up(I a,I b) {assert(a>=0 && b>0);return (a+b-1)/b;}
I times(I a,I b) {return up(a*b,one);}
I power(I a,int k) {I z=one;while(k--)z=times(z,a);return z;}
bool bound(T lo,T hi) {
    T b{},k{},j{},prev{},end{},trial{};
    auto derivative=[&](T x,T& out) {
        T p{};
        for(int i=0;i<3;i++) {
            if(x[i]*4>7*one)return false;
            const I slope=std::max<I>(0,23*hi[i]-13*one);
            p[i]=up(slope*one+(10*hi[i]-slope)*x[i],10*one);
        }
        for(int i=0;i<3;i++) {
            const I den=one*one-p[(i+1)%3]*p[(i+2)%3];
            if(3*den<one*one)return false;
            out[i]=up(one*one*one,den);
        }
        return true;
    };
    if(!derivative(b,prev))return false;
    for(int h=0;h<slices;h++) {
        for(int i=0;i<3;i++)trial[i]=b[i]+up(3*one,slices);
        for(int refinement=0;refinement<2;refinement++) {
            if(!derivative(trial,end))return false;
            for(int i=0;i<3;i++)trial[i]=b[i]+up(prev[i]+end[i],2*slices);
        }
        b=trial;
        if(!derivative(b,end))return false;
        for(int i=0;i<3;i++) {
            k[i]+=up(power(prev[i],5)+power(end[i],5),2*slices);
            j[i]+=up(power(prev[i],6)+power(end[i],6),2*slices);
        }
        prev=end;
    }
    for(int i=0;i<3;i++) {
        const I q=std::min(hi[i],up(13*one,23));
        const I r=std::min(q,up(13*(one-lo[i]),10));
        if(times(r,power(end[i],5))>6*one)return false;
        if(lo[i]*23<13*one && 1000*times(q,k[i])>999*one)return false;
        if(hi[i]*23>=13*one && 13000*k[i]>22999*one)return false;
        if(lo[i]<=one/2) {
            const I a=std::min(hi[i],one/2);
            if(times(a,power(end[i],6))>12*one || 2*times(a,j[i])>3*one)return false;
            if(hi[2]==one && 5*times(a,j[i])>4*one)return false;
        }
    }
    return true;
}
long count=0;
int depth=0;
void boxes(I a,I b,I w,int l){
    if(a>b+w || a+2*b>sum || a+b+2*w<sum-one)return;
    T lo={a,b,std::max(b,sum-a-b-2*w)};
    T hi={std::min(a+w,b+w),std::min(b+w,(sum-a)/2),std::min(one,sum-a-b)};
    // Here a and sum are even at every tested depth.
    for(int i=0;i<3;i++)if(hi[i]<lo[i])return;
    if(bound(lo,hi)){count++;depth=std::max(depth,l);return;}
    assert(l<20);
    for(int i=0;i<4;i++)boxes(a+(i%2)*(w/2),b+(i/2)*(w/2),w/2,l+1);
}
int main(){boxes(0,0,one,0);std::cout<<count<<" rectangles, depth "<<depth<<"\n";}
