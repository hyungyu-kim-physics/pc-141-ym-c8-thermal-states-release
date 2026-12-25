from pathlib import Path
import subprocess, re
root = Path(__file__).resolve().parent
for name, lines in [('Interface', []), ('RejectWindow', [4,6,8])]:
    file = root / (name+'.lean')
    run = subprocess.run(['lean', str(file)], stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
    log = run.stdout.replace(str(root) + '/', '')
    print(log)
    errors = [int(s) for s in re.findall(name+r'\.lean:(\d+):\d+: error:', log)]
    if bool(run.returncode) != bool(lines) or errors != lines or log.count('error:') != len(lines):
        raise SystemExit('Unexpected Lean result for '+name)
    if name=='Interface' and ('sorryAx' in log or 'Wilson.cubic_from_envelope' not in log):
        raise SystemExit('Unexpected interface output')
print('PASS expanded interface and Window rejections 4, 6, 8')
