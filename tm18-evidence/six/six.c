/* Six-state enumeration, k=6 and prefix cap=36. Two distinct zero-reading
   move directions are necessary before the head can revisit a written one
   on a blank tape. We may start directly with the first 0->1 instruction.
   All reachability tests are necessary.  By design there is no halting-time cutoff.
   A missing row is assigned when first read. Undecided table cases go
   to a finite invariant or are emitted as open. See README for the proof. */
#include "frontier.h"
int printf(const char*,...);int fflush(void*);int atoi(const char*);long clock(void);
typedef unsigned long long W;
#define B(i) (1ULL<<(i))
#define LOW(i) (B(i)-1)
#define NMAX 8
enum { k=6,nmax=36 };
static int t[2*NMAX],needStart=-1,needSecond=-1,needThird=-1,needFourth=-1,dbg;
static W mask[16][4],active[16][5][16];
static W reasons[20],visits[20],whole,win[20],open,searchN;
typedef struct{ W l,r;int state,pos; } Pt;
typedef struct{ W src,tar; int term; } Task;
static Task tasks[40];static int nt;
static void example(int p,int q){
    tasks[nt++]=(Task){Fpair(p,q), p==1?B(q+2)-2:
       (Fprime(p)&&Fprime(q))?Fpair(p+q,2):Fpair(p-1,q+1),p==1};
}
static void printTable(){
    for(int i=0;i<2*k;i++){
        int v=t[i];
        if(v<0)printf("---");else printf("%d%c%c",v&1,v&2?'R':'L',65+v/4);
    }
    printf("\n");
}
static void init(){
    /* Four necessary features: into entry, into B on a written 1,
       some 0->1 and some 1->0. For a partially built table only
       remove moves incapable of supplying a feature by the last slot. */
    for(int i=0;i<2*k;i++){
        t[i]=-2;
        for(int v=0;v<4*k;v++){
            W m=B(v);
            if(v==1||v==2)mask[i][0]|=m;
            if(v==5||v==7)mask[i][1]|=m;
            if(!(i&1)&&(v&1))mask[i][2]|=m;
            if((i&1)&&!(v&1))mask[i][3]|=m;
        }
        for(int j=0;j<=4;j++)for(int f=0;f<16;f++){
            W u=LOW(4*k);
            if(j==1)for(int a=0;a<4;a++)if(f&(1<<a))u&=mask[i][a];
            if(j==2&&(f&3)==3)u&=(mask[i][0]|mask[i][1]);
            if(j==2&&(f&12)==12)u&=(mask[i][2]|mask[i][3]);
            active[i][j][f]=u;
        }
    }
    t[2]=-1;
    example(1,2);example(2,2);example(2,4);example(1,3);example(4,7);example(3,3);example(2,3);
    example(1,6);example(9,2);example(2,9);example(3,5);example(5,2);
}
static int feature[16][32];
/* Step a precise prefix. The left and right words are never truncated:
   selected input length <= 16, cap <= 40. If the target is absent so far,
   a repeated live half-tape with no intervening turn behind the source
   proves eternal drift. For a non-terminal target we use the frozen
   far-bit argument and only reject if that bit prevents the target. */
static inline int prefix(W right,W dest,int st,int halt,int cap){
   W left=0,ol=0,orr=right;
   int os=st,op=0,head=0,lo=0,hi=0;
   for(int j=0;j<cap;j++){
       int i=2*st+(right&1),v=t[i];
       if(v<0)return v==-2?i:-2;
       if(v&2){left=left*2+(v&1);right>>=1;head++;if(head>hi)hi=head;}
       else{right=(right>>1)*4+2*(v&1)+(left&1);left>>=1;head--;if(head<lo)lo=head;}
       st=v/4;
       if(st==halt&&left==(W)halt&&right==dest)return -1;
       if(st==os){
          if(left==ol&&right==orr)return -2;
          if(lo==op&&head>op&&orr==right&&(halt||left))return -2;
          if(hi==op&&head<op&&ol==left&&((orr^right)&1)==0&&
             (halt||right>=(1ULL<<(64-__builtin_clzll(dest)))))return -2;
       }
       if(((j+1)&(j+2))==0){ol=left;orr=right;lo=hi=op=head;os=st;}
   }
   return -1;
}

/* For the last slot, intersect all admissible last uses. The preimage of
   each required output is exact. An incomplete or oversized reverse tree
   never constrains the transition. Working backwards by 8 moves can
   shift either untruncated half at most 8 extra places. */
static unsigned arriving[36];
#define FULL 0xffffffffU
static unsigned possible(Task a,int st,W l,W r,int fuel){
   if(!fuel)return FULL;
   if(st==0&&l==0&&r==a.src)return FULL;
   if(!a.src&&!l&&!r)return FULL;
   int x=4*st+2+(int)(l&1),y=4*st+(int)((r>>1)&1);
   unsigned m=((unsigned)1<<x)|((unsigned)1<<y);
   unsigned in=arriving[x]|arriving[y];
   if(in&(in-1))return FULL;
   if(!in)return m;
   int i=__builtin_ctz(in);
   if(arriving[x])return m|possible(a,i/2,l>>1,2*r+(i&1),fuel-1);
   return m|possible(a,i/2,l*2+(r&1),r/4*2+(i&1),fuel-1);
}
static inline unsigned restrictLast(unsigned a){
   a&=possible(tasks[0],1,1,14,7);
   if(!a)return 0;
   a&=possible((Task){0,119,0},0,0,119,7);
   if(!a)return 0;
   a&=possible(tasks[1],0,0,tasks[1].tar,7);
   if(a)a&=possible(tasks[2],0,0,tasks[2].tar,7);
   return a;
}
static int startOK(){
   for(int s=0;s<k;s++)if(t[2*s]>=0 && (t[2*s]&1) && prefix(0,119,s,0,26)!=-2)return 1;
   return 0;
}
static int filter(int begin){
    if(!startOK())return 1;
    for(int i=begin;i<nt;i++){
        Task z=tasks[i];if(prefix(z.src,z.tar,0,z.term,24)==-2)return 2;
    }
    if(Fclosed(k,t,1,2,1,256)||Fclosed(k,t,0,0,1,256))return 4;
    if(Fclosed(k,t,1,2,2,512)||Fclosed(k,t,0,0,2,512)||Fclosed(k,t,2,4,2,512))return 5;
    int r=Fscan(k,t,3,6,13,80000);
    if(r)return 3+r/100;
    return 0;
}
static void branch(int remain,int used,int f,int begin,int dep,int dirs){
   visits[dep]++;
   if(remain==0){
       whole++;int r=filter(begin);win[r]++;
       if(!r){printTable();if(++open%2000==0)fflush(0);}
       return;
   }
   /* If the last potential read-0 or read-1 slot has disappeared,
      missing write directions cannot be supplied. */
   if((((f&4)||dirs)&&!(remain&0x5555))||((f&8)&&!(remain&0xaaaa)))return;
   int pos=begin,i=-1;
   for(;pos<nt;pos++){
       Task u=tasks[pos];i=prefix(u.src,u.tar,0,u.term,nmax);
       if(i>=0)break;
       if(i==-2)return;
   }
   if(i<0)i=__builtin_ctz((unsigned)remain);
   if(i/2>=used)used=i/2+1;
   int next=remain^(1<<i),n=2*k-1-dep;
   W allowed=LOW(4*(used+(used<k)))&active[i][n>4?4:n][f];
   if(dep==0&&needStart>=0)allowed&=B(needStart);
   if(dep==1&&needSecond>=0)allowed&=B(needSecond);
   if(dep==2&&needThird>=0)allowed&=B(needThird);
   if(dep==3&&needFourth>=0)allowed&=B(needFourth);
   if(!(next&0x5555)){
       if(dirs==3)return;
       if(dirs==1)allowed&=0x33333333ULL;
       if(dirs==2)allowed&=0xccccccccULL;
   }
   if(n==1&&allowed)allowed=restrictLast((unsigned)allowed);
   while(allowed){
      int v=__builtin_ctzll(allowed);allowed&=allowed-1;
      t[i]=v;
      if(n==1){
         whole++;
         int r=filter(pos);
         win[r]++;
         if(!r){printTable();if(++open%2000==0)fflush(0);}
      }else{
         arriving[v]|=1u<<i;
         branch(next,used+(v/4==used),f&~feature[i][v],pos,dep+1,(i&1)?dirs:dirs&~(1<<((v>>1)&1)));
         arriving[v]^=1u<<i;
      }
   }
   t[i]=-2;
}
int main(int argc,char** argv){
    if(argc<3||atoi(argv[1])!=k||atoi(argv[2])!=nmax)return 3;
    if(argc>3)needStart=atoi(argv[3]);if(argc>4)needSecond=atoi(argv[4]);
    if(argc>5)needThird=atoi(argv[5]);if(argc>6)needFourth=atoi(argv[6]);
    if(k<2||k>NMAX||nmax<1||nmax>40||needStart>=32||needSecond>=32)return 1;
    init();
    for(int i=0;i<2*k;i++)for(int v=0;v<4*k;v++)
       for(int a=0;a<4;a++)if((mask[i][a]>>v)&1)feature[i][v]|=1<<a;
    long st=clock();
    branch(((1<<(2*k))-1)^4,2,15,0,0,3);
    printf("Visits");for(int i=0;i<2*k;i++)printf(" %llu",visits[i]);printf("\n");
    printf("ByTest");for(int a=0;a<12;a++)printf(" %llu",win[a]);printf("\n");
    printf("Full %llu Unknown %llu Seconds %.3f\n",whole,open,.001*(clock()-st));return 0;
}
