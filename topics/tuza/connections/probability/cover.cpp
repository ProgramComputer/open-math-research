#include <algorithm>
#include <cassert>
#include <iostream>
#include <array>
using namespace std;
using I=long long;
using V=array<I,3>;
const I S=1<<25, M=64;
I steps=0,leaves=0,depth=0;
I ceildiv(I x,I y){return (x+y-1)/y;}
I mul(I x,I y){return ceildiv(x*y,S);}
I pow5(I x){I y=mul(x,x);return mul(x,mul(y,y));}
bool check(V l,V u){
    V a,r,B={},K={},J={};
    for(int i=0;i<3;i++){
        I A=max(0LL,23*u[i]-13*S);
        a[i]=ceildiv(A,10); r[i]=ceildiv(10*u[i]-A,10);
    }
    auto deriv=[&](V b,V& d){
        V p;
        for(int i=0;i<3;i++){
            if(b[i]*4>7*S)return false;
            p[i]=a[i]+mul(r[i],b[i]);
        }
        for(int i=0;i<3;i++){
            I t=S-mul(p[(i+1)%3],p[(i+2)%3]);
            if(t*3<S)return false;
            d[i]=ceildiv(S*S,t);
        }
        return true;
    };
    for(int m=0;m<M;m++){
        steps++;
        V trial,d0,d1;
        if(!deriv(B,d0))return false;
        for(int i=0;i<3;i++)trial[i]=B[i]+3*S/M;
        for(int j=0;j<3;j++){
            if(!deriv(trial,d1))return false;
            for(int i=0;i<3;i++)trial[i]=B[i]+ceildiv(d0[i]+d1[i],2*M);
        }
        for(int i=0;i<3;i++){
            B[i]=trial[i];
            I b=pow5(d0[i]),c=pow5(d1[i]);
            K[i]+=ceildiv(b+c,2*M);
            J[i]+=ceildiv(mul(b,d0[i])+mul(c,d1[i]),2*M);
        }
    }
    V d;
    if(!deriv(B,d))return false;
    for(int i=0;i<3;i++){
        I rmax=min({u[i],ceildiv(13*S,23),ceildiv(13*(S-l[i]),10)});
        if(mul(rmax,pow5(d[i]))>6*S)return false;
        if(2*l[i]<=S){
            I q=min(u[i],S/2);
            if(mul(q,mul(pow5(d[i]),d[i]))>12*S)return false;
            if(2*mul(q,J[i])>3*S)return false;
            if(u[2]==S && 5*mul(q,J[i])>4*S)return false;
        }
        if(u[i]*23>=13*S && (13*K[i]+ceildiv(S,1000)>23*S))return false;
        if(23*l[i]<13*S && (mul(min(u[i],ceildiv(13*S,23)),K[i])+ceildiv(S,1000)>S))return false;
    }
    return true;
}
void verify(V l,I w,I level){
    V h;
    for(int i=0;i<3;i++)h[i]=l[i]+w;
    I t=3*S/2-l[0]-l[1]-l[2];
    if(t<0||t>3*w||l[0]>h[1]||l[1]>h[2]||l[0]>h[2])return;
    V u,b;
    for(int i=0;i<3;i++){
        u[i]=l[i]+min(w,t);
        b[i]=l[i]+max(0LL,t-2*w);
    }
    if(check(b,u)){leaves++;depth=max(depth,level);return;}
    if(level>18){cerr<<l[0]*1./S<<' '<<l[1]*1./S<<' '<<l[2]*1./S<<endl;exit(1);}
    for(int j=0;j<8;j++){
        V y=l;
        for(int i=0;i<3;i++)if((j>>i)&1)y[i]+=w/2;
        verify(y,w/2,level+1);
    }
}
int main(){verify({},S,0);cout<<leaves<<' '<<depth<<' '<<steps<<endl;}
