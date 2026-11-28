#include <stdio.h>
#include <stdlib.h>
#include <math.h>
/* Sanity checks for c fixed:
   (1) sum_{d<=x} nu(d), sum |S(h,d)| for h=1,2,3  (roots of x^3 = c mod d)
   (2) pairs (t,d), d | c - t^3, |t|<=T, by range of d, and how many satisfy the square condition */
int main(int argc,char**argv){
  long c=atol(argv[1]); long T=atol(argv[2]); long D=(long)(1.6*T)+2;
  double sumnu=0, sa[4]={0,0,0,0};
  long pairs_small=0,pairs_mid=0,pairs_top=0,bad_small=0,bad_mid=0,bad_top=0;
  char *badt=calloc(2*T+1,1);
  double cr=cbrt(4.0*(pow((double)T,3)+fabs((double)c)));
  for(long d=1;d<=D;d++){
    long cm=((c%d)+d)%d; int nr=0; double re[4]={0,0,0,0}, im[4]={0,0,0,0};
    for(long x=0;x<d;x++){
      if((( (__int128)x*x%d)*x)%d==cm){
        nr++;
        for(int h=1;h<=3;h++){ double a=2*M_PI*h*(double)x/d; re[h]+=cos(a); im[h]+=sin(a);}  
        /* all t = x + d*m in [-T,T] */
        long m0=(-T-x)/d-1;
        for(long m=m0;;m++){ long t=x+d*m; if(t<-T) continue; if(t>T) break;
          __int128 N=(__int128)c-(__int128)t*t*t; if(N==0) continue; if(N<0) N=-N;
          if((__int128)d*d*d>4*N) continue;
          double r=(double)d/(double)T;
          __int128 v=4*N/d-(__int128)d*d; int bad=0;
          if(v>=0 && v%3==0){ __int128 q=v/3; long s=(long)sqrtl((long double)q); while((__int128)s*s>q)s--; while((__int128)(s+1)*(s+1)<=q)s++; if((__int128)s*s==q && ((s-d)%2==0)) bad=1; }
          if(r<=0.01){pairs_small++; bad_small+=bad;} else if(r<=0.2){pairs_mid++; bad_mid+=bad;} else {pairs_top++; bad_top+=bad;}
          if(bad) badt[t+T]=1;
        }
      }
    }
    if(d<=T){ sumnu+=nr; for(int h=1;h<=3;h++) sa[h]+=sqrt(re[h]*re[h]+im[h]*im[h]); }
  }
  long nb=0; for(long i=0;i<=2*T;i++) nb+=badt[i];
  printf("c=%ld T=%ld  sum_{d<=T} nu(d)/T = %.4f   avg|S(h,d)|/nu: h=1 %.4f h=2 %.4f h=3 %.4f\n",c,T,sumnu/T,sa[1]/sumnu,sa[2]/sumnu,sa[3]/sumnu);
  printf("  pairs d<=T/100: %ld (bad %ld) | T/100<d<=T/5: %ld (bad %ld) | d>T/5: %ld (bad %ld) | distinct bad t: %ld of %ld\n",pairs_small,bad_small,pairs_mid,bad_mid,pairs_top,bad_top,nb,2*T+1);
}
