// Equivariant inner codes: message (c in [s], a in Z_q^d); coordinate t: value <alpha_t,a> + h_t(c) mod q.
// Draw distribution: class c w.p. lam_c (uniform unless given), a uniform.
// Psep exact (double) by enumerating class multisets x (a_1=0, a_2..a_q in Z_q^d).
// usage: eq q s d L iters seed T0 [initfile]
#include <stdio.h>
#include <stdlib.h>
#include <math.h>
#include <string.h>
#include <stdint.h>
int q,s,d,L; int al[64][8]; int h[64][16]; double lam[16];
int Q; int OPTL=1; // q^d
static unsigned long long rng=88172645463325252ULL;
static inline unsigned long long xr(){rng^=rng<<13;rng^=rng>>7;rng^=rng<<17;return rng;}
static inline double ur(){return (xr()>>11)*(1.0/9007199254740992.0);}
long long sepc[4096]; double coefm[4096];
double fact(int n){double r=1;for(int i=2;i<=n;i++)r*=i;return r;}
int nms; int ms[4096][8]; double msw[4096];
int lin[64][4096]; // <alpha_t, a> for a index
long long NA; // q^{d(q-1)}
uint8_t *cnt; double P;
int adig[4096][8];
void setlin(int t){ for(int a=0;a<Q;a++){int v=0; for(int i=0;i<d;i++) v+=al[t][i]*adig[a][i]; lin[t][a]=v%q;} }
unsigned full;
static inline int sepat(int t,int m,long long x){
  unsigned msk=1u<<(h[t][ms[m][0]]%q);
  for(int j=1;j<q;j++){int a=x%Q; x/=Q; unsigned b=1u<<((lin[t][a]+h[t][ms[m][j]])%q); if(msk&b) return 0; msk|=b;}
  return 1;
}
double calcP(){double P2=0; for(int m=0;m<nms;m++){double pr=coefm[m]; for(int k=0;k<q;k++) pr*=lam[ms[m][k]]; P2+=pr*(double)sepc[m]/NA;} return P2;}
void optlam(int it){ for(int r=0;r<it;r++){ double g[16]={0}; for(int m=0;m<nms;m++){double pr=coefm[m]; for(int k=0;k<q;k++) pr*=lam[ms[m][k]]; pr*=(double)sepc[m]/NA; for(int k=0;k<q;k++) g[ms[m][k]]+=pr;} double Z=0; for(int c=0;c<s;c++)Z+=g[c]; if(Z<=0) return; for(int c=0;c<s;c++) lam[c]=g[c]/Z; } }
void initall(){
  long long idx=0;
  for(int m=0;m<nms;m++){ sepc[m]=0; for(long long x=0;x<NA;x++,idx++){int c=0; for(int t=0;t<L;t++) c+=sepat(t,m,x); cnt[idx]=c; if(c) sepc[m]++;}}
  P=calcP();
}
double trychange(int t,int commit,int *oldal,int *oldh){ // assumes al/h for t already changed and lin recomputed; old in params
  // compute delta P
  static int linold[4096]; static int hold[16];
  for(int a=0;a<Q;a++){int v=0; for(int i=0;i<d;i++) v+=oldal[i]*adig[a][i]; linold[a]=v%q;}
  static long long dsep[4096]; double dP=0; long long idx=0;
  for(int m=0;m<nms;m++){ dsep[m]=0; for(long long x=0;x<NA;x++,idx++){
      // old sep
      long long y=x; unsigned msk=1u<<(oldh[ms[m][0]]%q); int so=1;
      for(int j=1;j<q;j++){int a=y%Q; y/=Q; unsigned b=1u<<((linold[a]+oldh[ms[m][j]])%q); if(msk&b){so=0;break;} msk|=b;}
      int sn=sepat(t,m,x);
      if(so!=sn){int c=cnt[idx], nc=c+sn-so; if(c==0&&nc>0) dsep[m]++; if(c>0&&nc==0) dsep[m]--; if(commit) cnt[idx]=nc;}
  }}
  for(int m=0;m<nms;m++) sepc[m]+=dsep[m];
  double Pn=calcP(); if(!commit) for(int m=0;m<nms;m++) sepc[m]-=dsep[m];
  return Pn-P;
}
int main(int argc,char**argv){
  q=atoi(argv[1]);s=atoi(argv[2]);d=atoi(argv[3]);L=atoi(argv[4]); long long iters=atoll(argv[5]); rng^=atoll(argv[6])*2654435761ULL; double T0=atof(argv[7]);
  full=(1u<<q)-1; Q=1; for(int i=0;i<d;i++)Q*=q; NA=1; for(int j=1;j<q;j++) NA*=Q;
  for(int a=0;a<Q;a++){int y=a; for(int i=0;i<d;i++){adig[a][i]=y%q;y/=q;}}
  for(int c=0;c<s;c++) lam[c]=1.0/s;
  // random init
  for(int t=0;t<L;t++){ do{ int nz=0; for(int i=0;i<d;i++){al[t][i]=xr()%q; nz|=al[t][i];} if(nz) break;}while(1); for(int c=0;c<s;c++) h[t][c]= xr()%q; }
  if(argc>8){FILE*f=fopen(argv[8],"r"); for(int t=0;t<L;t++){for(int i=0;i<d;i++) fscanf(f,"%d",&al[t][i]); for(int c=0;c<s;c++) fscanf(f,"%d",&h[t][c]);} fclose(f);}
  if(argc>9){ for(int c=0;c<s;c++) lam[c]=atof(argv[9+c]); }
  // multisets
  nms=0; int c[10]; for(int i=0;i<q;i++)c[i]=0;
  while(1){ double coef=fact(q),pr=1; int i=0; while(i<q){int j=i; while(j<q&&c[j]==c[i])j++; coef/=fact(j-i); i=j;}
    for(int k=0;k<q;k++){pr*=lam[c[k]]; ms[nms][k]=c[k];} msw[nms]=coef*pr/(double)NA; coefm[nms]=coef; nms++;
    int k=q-1; while(k>=0&&c[k]==s-1)k--; if(k<0)break; c[k]++; for(int j=k+1;j<q;j++)c[j]=c[k]; }
  cnt=malloc((size_t)nms*NA);
  for(int t=0;t<L;t++) setlin(t);
  initall(); double best=P; int bal[64][8],bh[64][16]; memcpy(bal,al,sizeof(al)); memcpy(bh,h,sizeof(h));
  for(long long it=0;it<iters;it++){
    double T=T0*(1-(double)it/iters)+1e-12;
    if(OPTL && it%50==0){ optlam(20); P=calcP(); }
    int t=xr()%L; int oa[8],oh[16]; memcpy(oa,al[t],sizeof(oa)); memcpy(oh,h[t],sizeof(oh));
    if(xr()%3==0 && d>0){ int nz; do{nz=0; for(int i=0;i<d;i++){al[t][i]=xr()%q; nz|=al[t][i];}}while(!nz);} else { h[t][xr()%s]=xr()%q; }
    setlin(t);
    double dP=trychange(t,0,oa,oh);
    if(dP>=0 || ur()<exp(dP/T)){ trychange(t,1,oa,oh); P+=dP; if(P>best+1e-15){best=P;  memcpy(bal,al,sizeof(al)); memcpy(bh,h,sizeof(h));} }
    else { memcpy(al[t],oa,sizeof(oa)); memcpy(h[t],oh,sizeof(oh)); setlin(t); }
  }
  memcpy(al,bal,sizeof(al)); memcpy(h,bh,sizeof(h)); for(int t=0;t<L;t++) setlin(t); initall(); if(OPTL){optlam(2000); P=calcP();}
  printf("lam:"); for(int c=0;c<s;c++) printf(" %.10f",lam[c]); printf("\n");
  printf("q=%d s=%d d=%d L=%d Psep=%.13f rate=%.13f\n",q,s,d,L,P,-log2(1-P)/(L*(q-1)));
  for(int t=0;t<L;t++){for(int i=0;i<d;i++)printf("%d ",al[t][i]); printf("| "); for(int c=0;c<s;c++)printf("%d ",h[t][c]); printf("\n");}
}
