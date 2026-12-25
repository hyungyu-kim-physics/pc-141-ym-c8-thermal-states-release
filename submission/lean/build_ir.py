"""Compile exactly the project files in modules.txt. Use LEAN_PATH with . first."""
import graphlib, os, pathlib, subprocess, concurrent.futures as cf
P=pathlib.Path
modules=P("modules.txt").read_text().splitlines()
def src(k):
    return P(k.replace(".","/")+".lean")
deps={k:[t.split()[1] for t in src(k).read_text().splitlines() if t.startswith("import ") and t.split()[1] in modules] for k in modules}
assert len(deps)==len(modules)==71
def compile_one(k):
    f=src(k)
    return subprocess.run(["lean","-j2","-o",str(f.with_suffix(".olean")),str(f)],text=True,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
if __name__=="__main__":
    subprocess.run(["lean","--version"],check=True)
    g=graphlib.TopologicalSorter(deps)
    g.prepare()
    jobs={}
    with cf.ThreadPoolExecutor(max_workers=int(os.getenv("IR_WORKERS","1"))) as pool:
        while g.is_active():
            for k in g.get_ready():
                jobs[pool.submit(compile_one,k)]=k
            for j in cf.wait(jobs,return_when=cf.FIRST_COMPLETED).done:
                k=jobs.pop(j)
                p=j.result()
                print(k,p.returncode,flush=True)
                print(p.stdout,flush=True)
                p.check_returncode()
                g.done(k)
    print("BUILD PASS",len(modules))
