// Exact-cover filter for one fixed 19-point heavy layout. Rust 2021, no crates.
// Input: pm15-grid-covers.txt. Each row is a bit set of old points, each new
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
fn solve(t:&[u32])->[u64;8]{
    let mut stats=[0;8];let ms=matchset(t,A);let ns=matchset(t,B);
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
        grids(&mut g,&mut u,&mut v,&mut |_|{stats[3]+=1;});
        if stats[3]>count{stats[2]+=1;}
    }}
    stats
}
fn main(){
    let args:Vec<_>=env::args().collect();let file=fs::read_to_string(&args[1]).unwrap();
    let jobs:Vec<_>=file.lines().skip(1).step_by(2).map(|l|{
        let x:Vec<_>=l.split(|c:char|!c.is_ascii_digit()).filter_map(|s|s.parse::<u32>().ok()).collect();
        assert_eq!(x.len(),111);
        let r:Vec<u32>=x.chunks(3).map(|a|a.iter().fold(0u32,|s,&x|s|(1<<x))).collect();
        assert!(r.iter().all(|m|m.count_ones()==3));r
    }).collect();
    let threads=args[2].parse::<usize>().unwrap();
    let next=AtomicUsize::new(0);
    thread::scope(|sc|{for _ in 0..threads{sc.spawn(||loop{
        let i=next.fetch_add(1,Ordering::Relaxed);if i>=jobs.len(){break}
        let st=solve(&jobs[i]);let mut w=io::stdout().lock();
        writeln!(&mut w,"{} {:?}",i,st).unwrap();w.flush().unwrap();
    });}});
}
