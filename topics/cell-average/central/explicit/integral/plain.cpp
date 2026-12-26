// Direct scalar products for a rerun without a library matrix multiply.
// One thread owns each group of eight rows. Every output element sums
// the products in ascending index order. Pad the right factor with zeros.
#include <thread>
#include <vector>

extern "C" void multiply(int n,int m,int k,int workers,
              const double* l,const double* r,double* out){
    auto work = [&](int first){
        for(int i=first*8;i<n;i+=8*workers){
            for(int j=0;j<m;j+=16){
                for(int u=0;u<8;u+=2){
                    double a[16]={},b[16]={};
                    for(int p=0;p<k;p++){
                        const double* v=r+j*k+p*16;
                        const double x=l[(i+u)*k+p], y=l[(i+u+1)*k+p];
                        for(int t=0;t<16;t++){
                            a[t]+=v[t]*x;
                            b[t]+=v[t]*y;
                        }
                    }
                    for(int t=0;t<16;t++){
                        out[(i+u)*m+j+t]=a[t];
                        out[(i+u+1)*m+j+t]=b[t];
                    }
                }
            }
        }
    };
    std::vector<std::thread> pool;
    for(int i=1;i<workers;i++)pool.emplace_back(work,i);
    work(0);
    for(auto& t:pool)t.join();
}
