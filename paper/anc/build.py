import sys
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parent))
if not __debug__: raise RuntimeError('run with assertions enabled')
"""Write deterministic compressed ROMs or check the deposit byte for byte."""
import hashlib,json,zlib
from query import reader,manifest
import machine as m
from bounds import certify
ROOT=Path(__file__).resolve().parent

def run(write=False):
    meta={}
    for scale,name in ((scale,name) for scale in ('','large-') for name in ('U+','U-','R8')):
        a=reader(name,large=bool(scale))
        desc=manifest(a)
        nest,exponent=certify(a)
        print('clock certificate',scale+name,'nest',nest,'steps < 2^'+str(exponent),'budget 2^'+str(128*a.k))
        image=a.image
        blob=image.first+b'\0'*(m.CODE//8-len(image.first))+image.second
        filename=scale+{'U+':'plus','U-':'minus','R8':'single'}[name]+'.rom.zlib'
        target=ROOT/filename
        if write: target.write_bytes(zlib.compress(blob,9))
        assert zlib.decompress(target.read_bytes())==blob
        desc.update(file=filename,uncompressed_sha256=hashlib.sha256(blob).hexdigest(),
                    parameters=a.params)
        meta[scale+name]=desc
        for i,value in enumerate(a.compiler.code):
            assert image.instruction(i)==value
        g=a.graph(1)
        bit0=((g.last<<m.FRAME)+a.c.outputs[1])<<a.c.e
        assert g.decode(bit0*512+3)[-1]==1
        assert g.decode((bit0+a.compiler.N)*512+3)[-1]==2
        assert len(blob)*8<a.compiler.N
        print(scale+name,desc['frame_words'],'AP words,',desc['bytecode'],'instructions,',
              desc['registers'],'registers,',desc['uncompressed_sha256'],flush=True)
    for scale in ('','large-'):
        for name in ('R+','R-'):
            a=reader(name,large=bool(scale))
            assert manifest(a)['image_sha256']==meta[scale+'U'+name[1]]['image_sha256']
    encoded=(json.dumps(meta,sort_keys=True,indent=2)+'\n').encode()
    if write: (ROOT/'manifest.json').write_bytes(encoded)
    assert (ROOT/'manifest.json').read_bytes()==encoded
    print('ROM prefixes match regeneration. Remaining bits are zero. R+ and R- reuse U+ and U-.')
if __name__=='__main__': run(sys.argv[1:]==['--write'])

