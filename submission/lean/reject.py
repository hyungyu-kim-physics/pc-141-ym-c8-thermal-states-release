from pathlib import Path
import re,subprocess
s=subprocess.run(['lean','RejectIR.lean'],text=True,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
print(s.stdout)
want=[i for i,l in enumerate(Path('RejectIR.lean').read_text().splitlines(),1) if '-- REJECT' in l]
got=list(map(int,re.findall(r'RejectIR\.lean:(\d+):\d+: error:',s.stdout)))
if not s.returncode or got!=want or len(want)!=7:
    raise SystemExit('Unexpected negative controls')
print('Expected rejections only:',got)
