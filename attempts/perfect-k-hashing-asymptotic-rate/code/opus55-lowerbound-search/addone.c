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
int Q; // q^d
static unsigned long long rng=88172645463325252ULL;
static inline unsigned long long xr(){rng^=rng<<13;rng^=rng>>7;rng^=rng<<17;return rng;}
static inline double ur(){return (xr()>>11)*(1.0/9007199254740992.0);}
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
void initall(){
  P=0; long long idx=0;
  for(int m=0;m<nms;m++) for(long long x=0;x<NA;x++,idx++){int c=0; for(int t=0;t<L;t++) c+=sepat(t,m,x); cnt[idx]=c; if(c) P+=msw[m];}
}
double trychange(int t,int commit,int *oldal,int *oldh){ // assumes al/h for t already changed and lin recomputed; old in params
  // compute delta P
  static int linold[4096]; static int hold[16];
  for(int a=0;a<Q;a++){int v=0; for(int i=0;i<d;i++) v+=oldal[i]*adig[a][i]; linold[a]=v%q;}
  double dP=0; long long idx=0;
  for(int m=0;m<nms;m++){ for(long long x=0;x<NA;x++,idx++){
      // old sep
      long long y=x; unsigned msk=1u<<(oldh[ms[m][0]]%q); int so=1;
      for(int j=1;j<q;j++){int a=y%Q; y/=Q; unsigned b=1u<<((linold[a]+oldh[ms[m][j]])%q); if(msk&b){so=0;break;} msk|=b;}
      int sn=sepat(t,m,x);
      if(so!=sn){int c=cnt[idx], nc=c+sn-so; if(c==0&&nc>0) dP+=msw[m]; if(c>0&&nc==0) dP-=msw[m]; if(commit) cnt[idx]=nc;}
  }}
  return dP;
}

int main(int argc,char**argv){
  // usage: addone q s d L initfile  -> exhaustive search over one extra coordinate (alpha projective, h_0=0)
  q=atoi(argv[1]);s=atoi(argv[2]);d=atoi(argv[3]);L=atoi(argv[4]);
  full=(1u<<q)-1; Q=1; for(int i=0;i<d;i++)Q*=q; NA=1; for(int j=1;j<q;j++) NA*=Q;
  for(int a=0;a<Q;a++){int y=a; for(int i=0;i<d;i++){adig[a][i]=y%q;y/=q;}}
  for(int c=0;c<s;c++) lam[c]=1.0/s;
  FILE*f=fopen(argv[5],"r"); for(int t=0;t<L;t++){for(int i=0;i<d;i++) fscanf(f,"%d",&al[t][i]); for(int c=0;c<s;c++) fscanf(f,"%d",&h[t][c]);} fclose(f);
  nms=0; int c[10]; for(int i=0;i<q;i++)c[i]=0;
  while(1){ double coef=fact(q),pr=1; int i=0; while(i<q){int j=i; while(j<q&&c[j]==c[i])j++; coef/=fact(j-i); i=j;}
    for(int k=0;k<q;k++){pr*=lam[c[k]]; ms[nms][k]=c[k];} msw[nms]=coef*pr/(double)NA; nms++;
    int k=q-1; while(k>=0&&c[k]==s-1)k--; if(k<0)break; c[k]++; for(int j=k+1;j<q;j++)c[j]=c[k]; }
  cnt=malloc((size_t)nms*NA);
  for(int t=0;t<L;t++) setlin(t);
  initall();
  double F=1-P; printf("base Psep=%.13f rate=%.13f\n",P,-log2(1-P)/(L*(q-1)));
  // failing list
  long long nf=0; for(long long i=0;i<(long long)nms*NA;i++) if(cnt[i]==0) nf++;
  int *fm=malloc(sizeof(int)*nf); long long *fx=malloc(sizeof(long long)*nf); nf=0;
  { long long idx=0; for(int m=0;m<nms;m++) for(long long x=0;x<NA;x++,idx++) if(cnt[idx]==0){fm[nf]=m;fx[nf]=x;nf++;} }
  printf("failing tuples %lld\n",nf);
  double bestg=-1; int t=L;
  // enumerate alpha: first nonzero entry =1
  int nh=1; for(int i=1;i<s;i++) nh*=q;
  for(long long av=1; av<Q; av++){ int a[8],y=av; for(int i=0;i<d;i++){a[i]=y%q;y/=q;} int fnz=-1; for(int i=0;i<d;i++) if(a[i]){fnz=i;break;} if(a[fnz]!=1) continue;
    memcpy(al[t],a,sizeof(int)*8); setlin(t);
    for(int hv=0; hv<nh; hv++){ int z=hv; h[t][0]=0; for(int i=1;i<s;i++){h[t][i]=z%q; z/=q;}
      double g=0; for(long long k=0;k<nf;k++) if(sepat(t,fm[k],fx[k])) g+=msw[fm[k]];
      double r=-log2(F-g)/((L+1)*(q-1));
      if(g>bestg){bestg=g; printf("gain %.13f rate %.13f alpha",g,r); for(int i=0;i<d;i++)printf(" %d",a[i]); printf(" h"); for(int i=0;i<s;i++)printf(" %d",h[t][i]); printf("\n"); fflush(stdout);}
    }}
}
