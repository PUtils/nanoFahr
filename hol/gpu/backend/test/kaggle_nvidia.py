# kaggle_nvidia.py: vendor_linux.sh on a Kaggle GPU machine's Tesla T4, with NVIDIA's own Vulkan driver.
# Kaggle mounts NVIDIA's kernel driver and CUDA but not the user-space graphics driver. This takes it from NVIDIA's installer of the
# same version, extracted into /tmp and never installed, points the Vulkan loader at it alone, and runs vendor_linux.sh from the
# bundle dataset. The Vulkan driver needs more than libGLX_nvidia and the libraries it links: without the rest of the installer's
# libraries its vkCreateInstance is missing. Writes nv-log.txt and vendor-results.txt; no file of NVIDIA's is kept.
import glob, os, re, subprocess
log = open('/kaggle/working/nv-log.txt', 'w')
def run(c, env=None):
    r = subprocess.run(c, shell=True, capture_output=True, text=True, env=env)
    log.write('$ ' + c + '\n' + r.stdout[-6000:] + r.stderr[-6000:] + '\nexit %d\n\n' % r.returncode); log.flush()
    return r
ver = re.search(r'Kernel Module.*?\s(\d+\.\d+\.\d+)\s', open('/proc/driver/nvidia/version').read()).group(1)
f, nv = 'NVIDIA-Linux-x86_64-%s.run' % ver, '/tmp/nv'
os.makedirs(nv, exist_ok=True)
for u in ['https://us.download.nvidia.com/tesla/%s/%s' % (ver, f), 'https://download.nvidia.com/XFree86/Linux-x86_64/%s/%s' % (ver, f)]:
    if run('curl -fsSL -o /tmp/%s %s' % (f, u)).returncode == 0: break
run('sh /tmp/%s --extract-only --target /tmp/nvx' % f)
run('cd /tmp/nvx && for x in lib*.so.%s libnvidia-api.so.1; do case $x in libcuda*|libnvidia-ml*|libnvcuvid*|libnvidia-encode*|'
    'libnvidia-opticalflow*) ;; *) cp -a $x %s/;; esac; done; ldconfig -n %s' % (ver, nv, nv))
open(nv + '/nvidia_icd.json', 'w').write('{"file_format_version": "1.0.1", "ICD": {"library_path": "%s/libGLX_nvidia.so.0", '
                                         '"api_version": "1.4"}}\n' % nv)
env = dict(os.environ, VK_ICD_FILENAMES=nv + '/nvidia_icd.json', VK_DRIVER_FILES=nv + '/nvidia_icd.json',
           LD_LIBRARY_PATH=nv + ':' + os.environ.get('LD_LIBRARY_PATH', ''))
src = glob.glob('/kaggle/input/**/vendor_linux.sh', recursive=True)[0]
d = os.path.dirname(src)
b = os.path.join(d, 'bundle.tar.gz')
os.chdir('/kaggle/working')
run('sh %s %s' % (src, b if os.path.isfile(b) else d), env)
run('rm -rf /tmp/nvx /tmp/%s %s' % (f, nv))
log.close()
