/* Direct audit of the new 17-state pairRules controller (Sesame7, 26 Dec
   2026, discussion #9250). The direct enumeration is independent of the wildcard search. It uses
   the same forward invariant checker frontier.h after full assignments.
   A repeated one-sided run contradicts NoRay in the full theorem.
   Build: clang -O3 direct17.c -o direct17.  No special C headers.
   Use ./direct17 14 15 for original O. 0 18 for all choices of entry.
   This program purposely does not use a search tree over free old cells. */
#define STATES 18
#define FMAX 6
#include "frontier.h"
typedef unsigned long long U;
int printf(const char*,...);int atoi(const char*);int fflush(void*);
static const char states[]="ABRDEFGHIJKLMNOPQS";
static const char raw[]=
 "1RA1RK" "0LM0RB" "1LP1LR" "1LQ1RD" "0LP1LE" "0RF1LM"
 "0LG1LH" "0LH0LI" "0RA1RL" "0LD0RD" "1RN1RP" "0RL1RF"
 "1LG1RB" "0RN0RB" "0RJ1RL" "0RO1LE" "0LD0LR";
static int orig[36],T[36],entry,stop;
static U count,fail,overflow,seenmove,live;
static int prime(int p){if(p<=1)return 0; for(int x=2;x*x<=p;x++)if(p%x==0)return 0;return 1;}
static U inp(int p,int q){return ((1ULL<<(p+q+3))-1)-(1ULL<<(p+1));}
typedef struct{int p,q;U start,goal;int forced;} Task;
static Task tests[60];static int nt;
static void add(int p,int q){
  U z=p==1?(1ULL<<(q+2))-2:!p?119:
        prime(p)&&prime(q)?inp(p+q,2):inp(p-1,q+1);
  int halt=p>0;
  for(int i=2;i<=p;i++) if(prime(i)&&prime(p+q-i))halt=0;
  tests[nt++]=(Task){p,q,p?inp(p,q):0,z,halt};
}
/* The current partial choice may contain -2 = unassigned (new row).
   A return code >=2 asks the caller to fill the corresponding new cell.
   0 proves a contradiction; 1 means this test needs no more of the table.
   The prefix until a query is independent of both missing values. */
static int check(int first,Task g,int limit){
  U l=0,r=g.start,ls=l,rs=r;
  int u=first,prev=u,x=0,y=0,low=0,high=0,end=g.p==1?stop:entry;
  for(int h=1;h<=limit;h++){
    int i=2*u+(r&1),v=T[i];
    if(v==-2)return i;
    if(v<0)return 0;
    if(v&2){
      if(l>>63)return 1;
      l=l*2+(v&1);r>>=1;x++;if(x>high)high=x;
    }else{
      if(r>>63)return 1;
      r=(r>>1)*4+2*(v&1)+(l&1);l>>=1;x--;if(x<low)low=x;
    }
    u=v>>2;
    if(u==end && r==g.goal && l==(g.p==1))return 1;
    if(u==prev){
      if(l==ls&&r==rs)return 0;
      /* For the non-forced tests the frozen part must prevent any later
         occurrence of the precise relative goal. */
      if(x>y&&low==y&&r==rs&&(g.forced||l!=0))return 0;
      if(x<y&&high==y&&l==ls&&((r^rs)&1)==0&&
         (g.forced||(r!=0&&__builtin_clzll(r)<__builtin_clzll(g.goal))))return 0;
    }
    if((h&(h+1))==0){y=low=high=x;ls=l;rs=r;prev=u;}
  }
  return 1;
}
static int diagnose(void){
   for(int j=0;j<4;j++){
      int b=check(entry,tests[j],114);if(b!=1)return b;
   }
   int ok=0,unknown=0;
   for(int h=0;h<18;h++){
      if(h==stop)continue;
      int b=check(h,tests[4],140);
      if(b==1){ok=1;break;}
      if(b>1)unknown=b;
   }
   if(!ok)return unknown;
   for(int j=5;j<nt;j++){
      int b=check(entry,tests[j],220);if(b!=1)return b;
   }
   return 1;
}
static void emit(void){
   int has=0;
   for(int i=0;i<36;i++)if((T[i]|2)==4*stop+3)has=1;
   if(!has){fail++;return;}
   int order[18]={entry,stop},inv[18],m=2;
   for(int i=0;i<18;i++)if(i!=entry&&i!=stop)order[m++]=i;
   for(int j=0;j<18;j++)inv[order[j]]=j;
   int temp[36];char buf[109];buf[108]=0;
   for(int i=0;i<36;i++){int a=T[2*order[i/2]+(i&1)];
      temp[i]=a<0?-1:inv[a>>2]*4+(a&3);
      if(a<0)buf[3*i]=buf[3*i+1]=buf[3*i+2]='-';
      else{buf[3*i]=(a&1)+'0';buf[3*i+1]=a&2?'R':'L';buf[3*i+2]='A'+inv[a>>2];}
   }
   if(Fscan(18,temp,1,3,12,2000)||Fscan(18,temp,4,6,16,20000)){fail++;return;}
   for(int j=0;j<28;j++){
      int p=Ftests[j][0],q=Ftests[j][1];
      Task t={p,q,p?inp(p,q):0,p==1?(1ULL<<(q+2))-2:!p?119:
          prime(p)&&prime(q)?inp(p+q,2):inp(p-1,q+1),1};
      int viable=0;
      if(!p){for(int i=0;i<18;i++)if(i!=stop&&check(i,t,512)){viable=1;break;}}
      else viable=check(entry,t,2000);
      if(!viable){fail++;return;}
   }
   printf("open %s\n",buf);live++;
}
static void inspect(U ways){
   seenmove++;
   int b=diagnose();
   if(!b){count+=ways;fail+=ways;return;}
   if(b==1){
       if(T[34]==-2)b=34;
       else if(T[35]==-2)b=35;
       else{emit();count++;return;}
   }
   if(b!=34&&b!=35){overflow++;return;}
   if(ways%72||T[b]!=-2){overflow++;return;}
   for(int v=0;v<72;v++){
       T[b]=v;inspect(ways/72);
   }
   T[b]=-2;
}
static void old(void){
   int slots[34],n=0;
   for(int x=0;x<34;x++)if(x!=2*stop)slots[n++]=x;
   U ways=stop==17?72:5184;
   inspect(ways);
   for(int i=0;i<n;i++){
      int u=slots[i];
      for(int a=0;a<72;a++)if(a!=orig[u]){
          T[u]=a;
          inspect(ways);
          if(stop==17)for(int j=i+1;j<n;j++){
              int v=slots[j];
              for(int b=0;b<72;b++)if(b!=orig[v]){
                  T[v]=b;inspect(ways);
              }
              T[v]=orig[v];
          }
      }
      T[u]=orig[u];
   }
}
int main(int argc,char**argv){
  int from=argc>1?atoi(argv[1]):14,to=argc>2?atoi(argv[2]):15;
  if(from<0||to>18||from>=to)return 3;
  for(int i=0;i<34;i++){
     int v=0;while(v<17&&raw[i*3+2]!=states[v])v++;
     if(v==17)return 4;
     T[i]=orig[i]=4*v+2*(raw[i*3+1]=='R')+raw[i*3]-'0';
  }
  T[34]=T[35]=-2;
  add(1,2);add(1,3);add(2,4);add(2,2);add(0,0);
  for(int n=5;n<12;n++)for(int p=1;p<=n-2;p++)add(p,n-p);
  for(entry=from;entry<to;entry++){
     for(stop=0;stop<18;stop++)if(entry!=stop){
        int old0=T[stop*2];T[stop*2]=-1;
        count=fail=live=seenmove=0;old();T[stop*2]=old0;
        if(count!=fail+live||count!=(stop==17?203789952:12151296)||overflow)return 2;
        printf("case %c %c total %llu tested %llu left %llu\n",states[entry],states[stop],count,seenmove,live);
        fflush(0);
     }
  }
  return 0;
}
