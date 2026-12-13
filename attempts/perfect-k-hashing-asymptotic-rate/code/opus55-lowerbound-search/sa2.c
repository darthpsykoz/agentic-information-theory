// SA with per-subset separation counts. q-subsets of N words, length L, alphabet q (q<=8).
// usage: sa2 q N L iters seed T0 [initfile]
#include <stdio.h>
#include <stdlib.h>
#include <math.h>
#include <string.h>
#include <stdint.h>
int q,N,L; int code[128][64]; unsigned full;
static unsigned long long rng=88172645463325252ULL;
static inline unsigned long long xr(){rng^=rng<<13;rng^=rng>>7;rng^=rng<<17;return rng;}
static inline double ur(){return (xr()>>11)*(1.0/9007199254740992.0);}
long long B[130][10]; uint8_t *cnt;
static inline long long rankset(int *s){long long r=0; for(int i=0;i<q;i++) r+=B[s[i]][i+1]; return r;}
double fact(int n){double f=1;for(int i=2;i<=n;i++)f*=i;return f;}
double rate(long long S){double F=1-fact(q)*S/pow(N,q); return -log2(F)/(L*(q-1));}
long long S;
void init_counts(){
  long long tot=B[N][q]; memset(cnt,0,tot); S=0; int idx[10];
  for(int i=0;i<q;i++) idx[i]=i;
  while(1){
    int c=0; for(int t=0;t<L;t++){unsigned m=0; for(int i=0;i<q;i++) m|=1u<<code[idx[i]][t]; if(m==full) c++;}
    long long r=rankset(idx); cnt[r]=c; if(c) S++;
    int i=q-1; while(i>=0 && idx[i]==N-q+i) i--; if(i<0) break; idx[i]++; for(int j=i+1;j<q;j++) idx[j]=idx[j-1]+1;
  }
}
// apply change code[w][t]: os->ns; if commit==0 just compute delta
long long move(int w,int t,int os,int ns,int commit){
  int others[128],m=0; for(int i=0;i<N;i++) if(i!=w) others[m++]=i;
  int k=q-1,idx[10],s[10]; long long d=0;
  for(int i=0;i<k;i++) idx[i]=i;
  while(1){
    unsigned mo=0; int dup=0; for(int i=0;i<k;i++){unsigned b=1u<<code[others[idx[i]]][t]; if(mo&b) dup=1; mo|=b;}
    if(!dup){
      int was=((mo|(1u<<os))==full), now=((mo|(1u<<ns))==full);
      if(was!=now){
        // build sorted set
        int p=0,ins=0; for(int i=0;i<k;i++){int o=others[idx[i]]; if(!ins && w<o){s[p++]=w;ins=1;} s[p++]=o;} if(!ins) s[p++]=w;
        long long r=rankset(s); int c=cnt[r]; int nc=c+(now?1:-1);
        if(c==0 && nc>0) d++; if(c>0 && nc==0) d--;
        if(commit) cnt[r]=nc;
      }
    }
    int i=k-1; while(i>=0 && idx[i]==m-k+i) i--; if(i<0) break; idx[i]++; for(int j=i+1;j<k;j++) idx[j]=idx[j-1]+1;
  }
  return d;
}
int main(int argc,char**argv){
  q=atoi(argv[1]);N=atoi(argv[2]);L=atoi(argv[3]); long long iters=atoll(argv[4]); rng^=atoll(argv[5])*2654435761ULL; double T0=atof(argv[6]);
  for(int n=0;n<130;n++){B[n][0]=1; for(int k=1;k<10;k++) B[n][k]= n==0?0: B[n-1][k-1]+B[n-1][k];}
  full=(1u<<q)-1; cnt=malloc(B[N][q]+1);
  for(int i=0;i<N;i++)for(int t=0;t<L;t++)code[i][t]=xr()%q;
  if(argc>7){FILE*f=fopen(argv[7],"r"); for(int i=0;i<N;i++){char buf[256]; fscanf(f,"%s",buf); for(int t=0;t<L;t++) code[i][t]=buf[t]-'0';} fclose(f);}
  init_counts(); long long best=S; static int bestc[128][64]; memcpy(bestc,code,sizeof(code));
  for(long long it=0;it<iters;it++){
    double T=T0*(1-(double)it/iters)+1e-9;
    int w=xr()%N,t=xr()%L,ns=xr()%q; int os=code[w][t]; if(ns==os) continue;
    long long d=move(w,t,os,ns,0);
    if(d>=0 || ur()<exp(d/T)){ move(w,t,os,ns,1); code[w][t]=ns; S+=d; if(S>best){best=S;memcpy(bestc,code,sizeof(code));}}
  }
  memcpy(code,bestc,sizeof(code)); init_counts();
  printf("q=%d N=%d L=%d S=%lld (chk %lld) rate=%.13f\n",q,N,L,best,S,rate(S));
  for(int i=0;i<N;i++){for(int t=0;t<L;t++)printf("%d",code[i][t]);printf("\n");}
}
