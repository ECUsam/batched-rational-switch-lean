"""Verify the shipped sources and optionally regenerate the kernel audit."""
from pathlib import Path
import hashlib,re,subprocess,sys,tomllib
root = Path(__file__).resolve().parent
def require(test, reason):
    if not test: raise ValueError(reason)
def read(name):
    return (root/name).read_text(encoding='utf-8-sig')
mods = set(tomllib.loads(read('lakefile.toml'))['lean_lib'][0]['roots'])
require(len(mods)==84,'module list')
require({p.stem for p in root.glob('*.lean')} == mods | {'Audit'},'unexpected Lean file list')
covered=set()
for line in read('SHA256SUMS').splitlines():
    digest,name=line.split('  ',1)
    require(Path(name).name==name and name not in covered,'invalid manifest')
    covered.add(name)
    require(hashlib.sha256((root/name).read_bytes()).hexdigest()==digest,'file changed '+name)
for name in mods|{'Audit'}:
    require((name+'.lean') in covered,'missing source '+name)
    require(not re.search(r'\b(sorry|admit|sorryAx|axiom|unsafe|implemented_by|native_decide)\b',
                          read(name+'.lean')),'inspect '+name)
def check(s):
    expected=re.findall(r'^#print axioms (\S+)',read('Audit.lean'),re.M)
    checked={}
    counts={}
    total=''
    for line in s.splitlines():
        line=line.strip()
        if not line:continue
        if line.startswith('MODULE '):
            _,name,num=line.split()
            require(name not in counts,'duplicate module '+name)
            counts[name]=int(num)
        elif line.startswith('AUDITED '):total=line
        else:
            m=re.fullmatch(r"'([^']+)' (?:does not depend on any axioms|depends on axioms: \[([^\]]+)\])",line)
            require(m is not None,'unexpected audit output '+line)
            require(m[1] not in checked,'repeated output')
            checked[m[1]]=set(m[2].split(', ')) if m[2] else set()
            require(checked[m[1]]<={'Classical.choice','propext','Quot.sound'},line)
    require(set(counts)==mods and sum(counts.values())==2919,'module coverage')
    require(total=='AUDITED 84 modules 2919 constants','missing full audit')
    require(len(checked)==len(expected)==35 and set(checked)==set(expected),'declaration audit')
    print(total+' and 35 selected declarations')
    return counts,checked
ref=check(read('audit.txt'))
print('Archive and recorded audit OK')
if sys.argv[1:]==['--build']:
    subprocess.run(['lake','build'],cwd=root,check=True)
    out=subprocess.check_output(['lake','env','lean','-DwarningAsError=true','Audit.lean'],cwd=root)
    require(check(out.decode('utf-8-sig'))==ref,'audit does not match rebuilt package')
    print('Rebuilt package and fresh audit OK')
elif sys.argv[1:]:
    raise SystemExit('python3 -B verify.py [--build]')