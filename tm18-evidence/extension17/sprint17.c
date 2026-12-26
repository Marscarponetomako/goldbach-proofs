/* Unbounded disproof of local edits. Run on tables normalized with entry A,
   stop B. Every other row may be the initial blank state. No test rejects
   merely because of reaching a time or a space limit. */
static unsigned long long used,block;
#define FREAD(s) (used|=(1ULL<<(s)))
#define FMAX 6
#define STATES 18
#include "frontier.h"
int scanf(const char*,...);int printf(const char*,...);int fflush(void*);int atoi(const char*);long clock(void);
static int t[36],holes[36],nh;
typedef unsigned long long W;
static W seen[12],permutation_count,total,open,branches,spent;
static unsigned target[40],origin[40];
static int end[40];
static void setup(){
    for(int i=0;i<28;i++){
        int p=Ftests[i][0],q=Ftests[i][1];
        origin[i]=p?Fpair(p,q):0;
        end[i]=p==1;
        target[i]=!p?Fpair(2,2):p==1?(1<<(q+2))-2:
        (Fprime(p)&&Fprime(q))?Fpair(p+q,2):Fpair(p-1,q+1);
    }
}
/* NoRay.onLegal/onPair in Rank18.lean: every legal trajectory, including an
accepted boot candidate, forbids exact and one-sided relative repeats at
any live prefix. The destination need not be a terminal configuration.
The integer overflow checks always mean inconclusive. */
static int sim(int i,int s,int cap){
    W l=0,r=origin[i],d=target[i],ol=0,orr=r;
    int h=0,lo=0,hi=0,os=s,oh=0;
    for(int j=0;j<cap;j++){
        int k=2*s+(r&1),v=t[k]; FREAD(k);
        if(v<0)return v==-2?k:-2;
        if(v&2){if(l>>63)return -1;l=2*l+(v&1);r>>=1;h++;if(h>hi)hi=h;}
        else{if(r>>63)return -1;r=(r>>1)*4+2*(v&1)+(l&1);l>>=1;h--;if(h<lo)lo=h;}
        s=v/4;
        if(s==end[i]&&l==(W)end[i]&&r==d)return -1;
        if(s==os){
            if(l==ol&&r==orr)return -2;
            if(lo==oh&&h>oh&&r==orr)return -2;
            if(hi==oh&&h<oh&&l==ol&&((orr^r)&1)==0)return -2;
        }
        if(((j+1)&(j+2))==0){ol=l;orr=r;lo=hi=oh=h;os=s;}
    }
    return -1;
}
static int boot(int cap){
    for(int i=0;i<18;i++)if(i!=1&&sim(1,i,cap)!=-2)return 1;
    return 0;
}

static int test(int i,int cap){used=0;return sim(i,0,cap)==-2;}
static int blank(int cap){used=0;return !boot(cap);}
static int invariant(int first,int last,int num,int limit){
   for(int m=first;m<=last;m++)for(int j=0;j<num;j++){
      used=0;
      if(Fclosed(18,t,Ftests[j][0],Ftests[j][1],m,limit))return 1;
   }
   return 0;
}
static int diagnose(){
    if(test(0,66))return 1;
    if(test(2,75)||test(3,75)||test(5,85)||test(6,100))return 2;
    if(blank(82))return 3;
    for(int i=4;i<13;i++)if(test(i,120))return 4;
    if(invariant(1,3,12,2000))return 5;
    if(blank(512))return 6;
    for(int i=0;i<28;i++)if(i!=1&&test(i,2000))return 7;
    if(invariant(4,FMAX,16,20000))return 8;
    return 0;
}
static W covered;
static W balls[37][5];static int mode;
static void show(){
    {
        printf("open ");
        for(int i=0;i<36;i++){int v=t[i];if(v<0)printf("---");else printf("%d%c%c",v&1,(v&2)?'R':'L','A'+v/4);}
        printf("\n");
    }open++;
}

/* An H(n) output has both neighbours 1. Its last step necessarily
   writes 1 and enters state B. Only reject if no remaining variable
   can provide this. The test is on the entire subproblem. */
static int arrives(void){
    for(int i=0;i<36;i++) if((t[i]|2)==7)return 1;
    return 0;
}
static W pw[5];
static void visit(W free,W assign,int budget,int n,int h){
    total++;
    if(!h && (!budget || !n) && !arrives()){ covered++; seen[9]++;return;}
    int why=diagnose(); seen[why]++;
    if(!why)show();
    if(!h&&!budget){covered++;return;}
    /* One representative uses the unchanged value in each optional cell
       and 0LA in each wildcard cell. Split only where the conflict uses a
       still-variable cell, by FIRST mismatch in that mask. The remaining
       suffix must agree with the representative on the whole mask. */
    W split=(assign|(budget?free:0)) & (why?used:~(W)0);
    while(split){
        int s=__builtin_ctzll(split); W bit=1ULL<<s;
        int optional=!!(free&bit);
        split^=bit;
        if(optional){free^=bit;n--;}else{assign^=bit;h--;}
        int saved=t[s];
        for(int v=0;v<72;v++)if(v!=saved){
            t[s]=v;visit(free,assign,budget-optional,n,h);
        }
        t[s]=saved;
    }
    covered+=balls[n][budget]*pw[h];
}
int main(int argc,char**argv){
    mode=argc>1?atoi(argv[1]):2;if(mode<0||mode>4)return 2;
    for(int i=0;i<37;i++)balls[i][0]=1;
    for(int j=1;j<5;j++){
        balls[0][j]=1;
        for(int i=1;i<37;i++)balls[i][j]=balls[i-1][j]+71*balls[i-1][j-1];
    }
    pw[0]=1;for(int i=1;i<=4;i++)pw[i]=72*pw[i-1];setup();char s[130];int caseNo=0;long begin=clock();
    while(scanf("%129s",s)==1){
        open=total=covered=0;W wild=0;
        for(int i=0;i<36;i++){
            if(s[i*3]=='?'&&i!=2){t[i]=0;wild|=1ULL<<i;continue;}
            t[i]=s[i*3]=='-'?-1:(s[i*3+2]-65)*4+2*(s[i*3+1]=='R')+s[i*3]-48;
            if((i==2)!=(t[i]==-1)||t[i]>=72||t[i]<-1)return 2;
        }
        int h=__builtin_popcountll(wild); if(h>4||mode>3)return 5;
        visit((((1ULL<<36)-1)^4)^wild,wild,mode,35-h,h);
        if(covered!=balls[35-h][mode]*pw[h])return 4;
        printf("Case %d ball %d checked %llu covered %llu left %llu sec %.2f\n",caseNo++,mode,total,covered,open,.001*(clock()-begin));
        permutation_count+=total;fflush(0);
    }
    printf("total %llu sec %.2f counts",permutation_count,.001*(clock()-begin));
    for(int i=0;i<=9;i++)printf(" %llu",seen[i]);printf("\n");return 0;
}
