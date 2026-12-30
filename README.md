# Vacuum underdetermination and an exterior-locality obstruction in bouncing loop quantum cosmology

Ali Reza Motavalli · 30 December 2026 · Private review copy

Start with **Paper/PC1786.pdf**. The source is **Paper/PC1786.tex**. The bibliography is included in the TeX file. **Sources.md** gives version-specific links and locators. **Proof-scope.md** maps the article to the formal results and identifies the mathematical inputs. **Verification/lean-replay.txt** contains the completed axiom audit. **SHA256SUMS** records every distributed file except itself.

## Rebuild Lean offline

Use Lean 4.37.1, Python 3.10 or later and a prebuilt Mathlib checkout with its Lake dependencies. The recorded revisions are in dependencies.json. The packages directory should contain mathlib and the other listed packages as siblings, each with the usual Lake build layout. This archive does not redistribute the toolchain or Mathlib. For a checkout with Git metadata the runner checks each package revision. It relies on the local build of each dependency matching its source.

From the directory containing this file, with the Lean executable on PATH, run

```sh
python3 replay.py --packages /path/to/project/.lake/packages
```

The runner accepts an explicit executable as well. The following uses the installed tools on the original Mac Studio.

```sh
R="$HOME/ATG-Research-Tools-20261226"
python3 replay.py --lean "$R/lean-4.37.1-darwin_aarch64/bin/lean" \
  --packages "$R/sources/realfp/RealFPMathlib/.lake/packages"
```

The runner uses one thread, a fresh temporary output directory and the existing read-only dependency builds. It checks the eight proof files in import order and then Audit.lean. It requires the inventory of named theorems to match the explicit axiom queries and rejects errors, warnings or axioms outside propext, Classical.choice and Quot.sound. There are no project-local compiled objects in the archive. The text and the proof guide explain which analytical results remain outside this audit.

## Typeset the article

The verified build used Tectonic 0.17.0 with locally cached resources. With a populated Tectonic cache, use

```sh
mkdir -p build
tectonic -C --keep-logs -o build Paper/PC1786.tex
```

The article is also ordinary XeLaTeX source with Latin Modern and AMS fonts. Multiple passes are needed for cross-references. Engine and font differences can change line breaks and PDF identifiers. The supplied PDF is the reviewed build.

## Check the distributed files

On macOS run the following from the extracted directory.

```sh
shasum -a 256 -c SHA256SUMS
```
