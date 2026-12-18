import sys
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parent))
if not __debug__: raise RuntimeError('run with assertions enabled')
"""Run sequentially to bound peak memory."""
import gc
import build,test_graph,test_css,test_letters,test_restore,test_comp,test_sparse,test_mutants,test_controller
def main():
    for module in (build,test_graph,test_css,test_letters,test_restore,test_comp,test_sparse,test_mutants,test_controller):
        print('\n--',module.__name__,'--',flush=True)
        module.run()
        gc.collect()
        print('PASS',module.__name__,flush=True)
    print('\nPASS all listed checks. See the paper appendix for coverage and limits.')
if __name__=='__main__': main()

