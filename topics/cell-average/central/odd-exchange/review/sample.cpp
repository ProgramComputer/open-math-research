// Use the original arithmetic as compiled, bypassing the grid driver only.
// The renamed original main is never called.
#pragma clang diagnostic push
#pragma clang diagnostic ignored "-Wreturn-type"
#define main unused_grid_driver
#include "../cert.cpp"
#undef main
#pragma clang diagnostic pop

int main() {
    const int samples[][4] = {
        {1,17,0,0},{4,20,16,0},{7,26,16,16},{9,29,12,7},
        {12,33,5,5},{14,39,15,1},{15,43,15,13},{16,56,7,3}
    };
    for(auto &row : samples) {
        double t=row[0]/16., h=row[1]/16., x=row[2]/16., y=row[3]/16.;
        Geometry first(x),second(y);
        for(int rev: {0,1}) {
            Ball f=projected(first,second,Coef(t,h,rev));
            std::printf("%d %d %d %d %d %d %a %a\n",m,row[0],row[1],
                row[2],row[3],rev,f.c,f.r);
        }
    }
}
