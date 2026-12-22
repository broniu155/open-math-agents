// Exhaustive paired-family screen for the four-inner-triple layout.
// Matching and exact-cover routines adapted from ../fam.rs.
// Input is covers.txt from ../nextbranches/census.py. Rust 2021, no crates.
// Each row is a bit set of old points, each new
// column a bit set of row indices. No pruning by heuristic score or timeout.
use std::{fs,env,thread,io::{self,Write}};
use std::sync::atomic::{AtomicUsize,Ordering};
const A:u32=(1<<17)|0xaa;
const B:u32=(1<<18)|0x154;
const S:u32=(1<<19)-1;
const R:u32=S ^ (A|B);
const HEAVY:[u32;4]=[1|6|(6<<8),1|24|(24<<8),1|96|(96<<8),1|384|(384<<8)];
type Rows=[u32;111];
type Mat=[(usize,usize);5];
type Fam=[u128;6];
fn bits(mut x:u128)->impl Iterator<Item=usize>{
    std::iter::from_fn(move||if x==0{None}else{let i=x.trailing_zeros();x&=x-1;Some(i as usize)})
}
fn matches(t:&[u32],mut left:u128,acc:&mut Mat,k:usize,out:&mut Vec<Mat>){
    if left==0{assert_eq!(k,5);out.push(*acc);return}
    let i=left.trailing_zeros() as usize;
    left&=left-1;
    for j in bits(left){if t[i]&t[j]==0{
        acc[k]=(i,j);
        matches(t,left^(1<<j),acc,k+1,out)
    }}
}
fn matchset(t:&[u32],h:u32)->Vec<Mat>{
    let mut v=vec![];
    let ids=(0..37).filter(|&i|t[i]&h==0).fold(0u128,|b,i|b|(1<<i));
    assert_eq!(ids.count_ones(),10);
    matches(t,ids,&mut [(0,0);5],0,&mut v);v
}
fn grids<F:FnMut(&[u32;25])>(g:&mut [u32;25],u:&mut[u32;5],v:&mut[u32;5],f:&mut F){
    let (mut best,mut pos,mut mask)=(10,25,0);
    for i in 0..25{if g[i]==0{
        let a=u[i/5]&v[i%5];
        if a==0{return}
        if a.count_ones()<best {best=a.count_ones();pos=i;mask=a;}
    }}
    if pos==25{f(g);return}
    while mask!=0{
        let b=mask&mask.wrapping_neg();mask-=b;
        g[pos]=b;u[pos/5]^=b;v[pos%5]^=b;
        grids(g,u,v,f);
        g[pos]=0;u[pos/5]^=b;v[pos%5]^=b;
    }
}
// Reconstruct all 111 incidences on the first 30 points. A nonempty
// cell at the outset is already supplied by a triple. The other cells
// give singletons. The two matchings share no complete edge.
fn old(t:&[u32],m:&Mat,n:&Mat,g:&[u32;25])->Rows{
    let mut l=[0;111];
    l[..4].copy_from_slice(&HEAVY);
    l[4]=A|(31<<19)|(1<<29);l[5]=B|(31<<24)|(1<<29);
    l[6..43].copy_from_slice(t);
    let mut k=43;
    for p in bits(R as u128){l[k]=(1<<p)|(1<<29);k+=1;}
    for (mat,start,side) in [(m,19,B),(n,24,A)]{
        for (i,&(a,b)) in mat.iter().enumerate(){
            let q=1<<(start+i);
            l[6+a]|=q;l[6+b]|=q;
            for x in bits((side&!(t[a]|t[b])) as u128){l[k]=q|(1<<x);k+=1}
        }
    }
    for (j,&mask) in g.iter().enumerate(){if mask.count_ones()==1{
        l[k]=mask|(1<<(19+j/5))|(1<<(24+j%5));k+=1;
    }}
    assert_eq!(k,111);
    let mut seen=[0u32;30];let mut deg=[0;30];
    for &r in &l{for i in bits(r as u128){
        let q=r^(1<<i);assert_eq!(seen[i]&q,0);seen[i]|=q;deg[i]+=1;
    }}
    assert!(seen.iter().all(|x|x.count_ones()==29));assert_eq!(deg,[11;30]);
    l
}
struct Search{
    l:Rows, pass:[u128;30],ban:[u128;111]
}
impl Search{
    fn new(l:Rows)->Self{
        let mut s=Self{l,pass:[0;30],ban:[0;111]};
        for i in 43..111{for p in bits(l[i] as u128){s.pass[p]|=1<<i;}}
        for i in 0..111{for p in bits(l[i] as u128){s.ban[i]|=s.pass[p];}}
        s
    }
    fn columns(&self,left:u32,allowed:u128,mask:u128,out:&mut Vec<u128>){
        if left==0{assert_eq!(mask.count_ones(),10);out.push(mask);return}
        let mut best=112;let mut pick=0;
        for x in bits(left as u128){
            let c=allowed&self.pass[x];if c==0{return}
            if c.count_ones()<best{best=c.count_ones();pick=c;}
        }
        for r in bits(pick){self.columns(left^self.l[r],allowed&!self.ban[r],mask|(1<<r),out)}
    }
    fn options(&self,h:usize)->(u128,Vec<u128>){
        let mut elig=0u128;
        for r in 6..111{if self.l[r]&self.l[h]==0{elig|=1<<r;}}
        assert_eq!(elig.count_ones(),60);
        let mut cols=Vec::with_capacity(530);
        for a in bits(elig&((1<<43)-1)){
            for b in (a+1)..43{
                if (elig>>b)&1==0 || self.l[a]&self.l[b]!=0 {continue}
                self.columns(((1<<30)-1)^(self.l[h]|self.l[a]|self.l[b]),
                    elig&!(self.ban[a]|self.ban[b]),(1<<a)|(1<<b),&mut cols)
            }
        }
        (elig,cols)
    }
    fn families(&self,h:usize)->Vec<Fam>{
        let (elig,cols)=self.options(h);
        match cols.len(){
            0..=448=>resolve::<7>(&cols,elig),
            449..=512=>resolve::<8>(&cols,elig),
            513..=640=>resolve::<10>(&cols,elig),
            641..=1024=>resolve::<16>(&cols,elig),
            _=>resolve::<64>(&cols,elig)
        }
    }
}
// Enumerate all six-element disjoint covers of the 60 off-heavy
// rows. Conflicting columns share a row other than their heavy.
fn resolve<const N:usize>(cols:&[u128],elig:u128)->Vec<Fam>{
    assert!(cols.len()<=64*N);
    let mut pass=[[0u64;N];111];
    for (i,&c) in cols.iter().enumerate(){for r in bits(c){pass[r][i/64]|=1<<(i%64)}}
    let mut conflict=vec![[0u64;N];cols.len()];
    for (i,&c) in cols.iter().enumerate(){for r in bits(c){
        for j in 0..N{conflict[i][j]|=pass[r][j]}
    }}
    fn dfs<const N:usize>(cols:&[u128],pass:&[[u64;N]],ban:&[[u64;N]],left:u128,allowed:[u64;N],
          depth:usize,sol:&mut Fam,out:&mut Vec<Fam>){
        if left==0{assert_eq!(depth,6);out.push(*sol);return}
        let (mut best,mut pivot)=(u32::MAX,0);
        for i in bits(left){
            let mut n=0;for j in 0..N{n+=(pass[i][j]&allowed[j]).count_ones()}
            if n==0{return}
            if n<best {best=n;pivot=i;}
        }
        for k in 0..N{
            let mut b=pass[pivot][k]&allowed[k];
            while b!=0{
                let c=k*64+b.trailing_zeros() as usize;b&=b-1;
                sol[depth]=cols[c];
                let mut a=allowed;for j in 0..N{a[j]&=!ban[c][j]}
                dfs(cols,pass,ban,left^cols[c],a,depth+1,sol,out);
            }
        }
    }
    let mut v=vec![];
    dfs(cols,&pass,&conflict,elig,[!0;N],0,&mut [0;6],&mut v);
    v
}
// Each column on a central heavy has to intersect each column on a
// different central heavy in exactly one non-heavy row.
#[inline]
fn compatible(a:&Fam,b:&Fam)->bool{
    for &x in a{for &y in b{if (x&y).count_ones()!=1{return false}}}
    true
}
const METRICS:usize=13;
type Counts=[u64;METRICS];

// The two full families can land on any two of four central sides
// under the relabeling. If they are compatible, either remaining
// side could have come from side 2. Test every distinct individual Y
// meeting each of the 42 columns once, without constraints among Ys.
fn test(l:Rows,counts:&mut Counts,id:usize){
    let s=Search::new(l);
    let mut fams=[Vec::new(),Vec::new(),Vec::new(),Vec::new()];
    for i in 0..4 {
        fams[i]=s.families(i);
        counts[4]+=fams[i].len() as u64;
    }
    let mut found=false;
    let mut survives=false;
    let mut candidates:[Option<Vec<u128>>;4]=[None,None,None,None];
    for i in 0..4 {
        for j in i+1..4 {
            counts[5]+=(fams[i].len()*fams[j].len()) as u64;
            for a in &fams[i] {
                for b in &fams[j] {
                    if !compatible(a,b) {continue}
                    let mut counts_y=Vec::new();
                    counts[6]+=1;
                    found=true;
                    for k in 0..4 {
                        if k==i||k==j {continue}
                        let opts=candidates[k].get_or_insert_with(||s.options(k).1);
                        let n=opts.iter().filter(|&&c| a.iter().chain(b.iter()).all(|&x|(x&c).count_ones()==1)).count();
                        counts_y.push(n);counts[8]+=1;
                        counts[9]+=n as u64;
                        counts[10]=counts[10].max(n as u64);
                        if n>=6 {
                            survives=true;
                            counts[11]+=1;
                            eprintln!("Survivor {id} {} {i} {j} {k} {n} {:?} {:?}",counts[3],a,b);
                        }
                    }
                    println!("HIT [{id}, {}, {i}, {j}, {:?}, {:?}, {:?}, {:?}]", counts[3], l,a,b,counts_y);
                }
            }
        }
    }
    counts[7]+=found as u64;
    counts[12]+=survives as u64;
}

fn solve(t:&[u32],id:usize)->Counts{
    let mut stats=[0;METRICS];let ms=matchset(t,A);let ns=matchset(t,B);
    stats[0]=(ms.len()*ns.len()) as u64;
    for m in &ms{for n in &ns{
        if m.iter().any(|e|n.contains(e)){continue}
        stats[1]+=1;
        let mut u=[0;5];let mut v=[0;5];let mut g=[0;25];
        for i in 0..5{
            u[i]=R&!(t[m[i].0]|t[m[i].1]);v[i]=R&!(t[n[i].0]|t[n[i].1]);
            for j in 0..5{for x in [m[i].0,m[i].1]{if x==n[j].0||x==n[j].1{g[i*5+j]=t[x]}}}
        }
        let count=stats[3];
        grids(&mut g,&mut u,&mut v,&mut |g|{stats[3]+=1;test(old(t,m,n,g),&mut stats,id)});
        if stats[3]>count{stats[2]+=1;}
    }}
    stats
}
fn main(){
    let args:Vec<_>=env::args().collect();
    let file=fs::read_to_string(&args[1]).unwrap();
    let jobs:Vec<_>=file.lines().skip(1).step_by(2).map(|l|{
        let x:Vec<_>=l.split(|c:char|!c.is_ascii_digit()).filter_map(|s|s.parse::<u32>().ok()).collect();
        assert_eq!(x.len(),111);
        let r:Vec<u32>=x.chunks(3).map(|a|a.iter().fold(0u32,|s,&x|s|(1<<x))).collect();
        assert!(r.iter().all(|m|m.count_ones()==3));r
    }).collect();
    let threads=args[2].parse::<usize>().unwrap();
    let next=AtomicUsize::new(0);
    let end=jobs.len();

    assert!(threads > 0 && end==2501);
    thread::scope(|sc|{for _ in 0..threads{thread::Builder::new().stack_size(32*1024*1024).spawn_scoped(sc,||loop{
        let i=next.fetch_add(1,Ordering::Relaxed);
        if i>=end{break}
        let st=solve(&jobs[i],i);
        let mut w=io::stdout().lock();
        writeln!(&mut w,"COUNT [{}, {:?}]",i,st).unwrap();w.flush().unwrap();
    }).unwrap();}});
}
