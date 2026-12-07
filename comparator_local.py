import json, pathlib, subprocess
p=pathlib.Path(subprocess.check_output(["lean","--print-prefix"],text=True).strip())
config=json.loads(pathlib.Path("comparator.json").read_text())
for name in ["leanexport","leanchecker","nanoda_bin","con-ron"]:
    if not (p/"bin"/name).is_file(): raise SystemExit("Missing kernel tool: "+name)
config["external_kernels"]={"nanoda":[str(p/"bin"/"nanoda_bin")],"con-ron":[str(p/"bin"/"con-ron")]}
pathlib.Path("comparator-local.json").write_text(json.dumps(config,indent=2)+"\n")
