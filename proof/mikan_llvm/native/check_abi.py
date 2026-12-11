"""Verify that the host adapter agrees with the extracted LLVM entry signature."""
from pathlib import Path
import re
import sys

lines = Path(sys.argv[1]).read_text().splitlines()
entry = next(
    (line for line in lines if line.startswith("define ") and " @mikan_verified(" in line),
    "",
)
match = re.match(r"define (.*) @mikan_verified\((.*) %[-.$\w]+\)", entry)
if not match:
    raise SystemExit("The exported entry doesn't have the expected single argument.")


result, args = (re.sub(r"\s+", "", ty) for ty in match.groups())
if result not in ("{i1024,{i1*,i1024*}}", "{i1024,{ptr,ptr}}") or args not in (
    "{i1024,{i1024,{i1024,{i1024,{i1024,i1024}}*}}}",
    "{i1024,{i1024,{i1024,ptr}}}",
):
    raise SystemExit(f"Unexpected extracted ABI: {entry}")
