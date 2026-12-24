# SAN-I

**Soft Assignment Networks: On the Computational Role Width of Operator Families**

Sink Edwards · Independent Researcher · [ORCID](https://orcid.org/0009-0000-5463-770X)

[Read the preprint on Zenodo](https://doi.org/10.5281/zenodo.25601370) · DOI `10.5281/zenodo.25601370`

How many roles must a linear model activate when a family of operators can share a limited number of assignment templates? This repository contains the experiments and selected Lean 4 proofs for that question.

A useful starting example compares a six-cycle with two disjoint triangles. At spectral tolerance 0.65, the cycle needs five roles with one template, while the triangles need six. With two templates the cycle needs five and the triangles need four. The ranking reverses even though the two families have the same aggregate operator.

## Reproduce the numerical checks

Run from the repository root with Python 3.11 or 3.12 and assertions enabled.

```sh
python3 -m venv .venv
source .venv/bin/activate
python -m pip install -r requirements.txt
python verify.py --diffusion
```

Omit `--diffusion` for the shorter run. The verifier works in a temporary directory, checks completion and positive realizations, and compares regenerated tables against `data/`. It checks row order and columns, ignores timing fields and allows numerical differences up to a relative tolerance of 1e-6 or absolute tolerance of 1e-9. The elasticity summary and tolerance curves use stored results. They do not repeat the finite-element solves.

| Question | Entry points in experiments/ | Reference data |
|---|---|---|
| Can a proposed subspace be realized with positive assignments? | check_completion.py | audit/completion.txt |
| How does the template budget change width? | d1_width.py, check_revision.py | d1_errors.csv, d1_widths.csv |
| How sensitive are the factors to conditioning and precision? | d2_controls.py | d2_controls.csv |
| What changes under different grouping and space choices? | library_sweep.py, adaptive_library.py | diffusion.csv, adaptive.csv |
| How does the separation vary across elastic bodies and tolerances? | d3_summary.py, check_revision.py | d3_*.csv, tolerances.csv |

To regenerate six figures from archived tables, run `mkdir -p figures`, then `python plots.py` and `python revision_plots.py`. The mesh illustration requires the external test coordinates described below.

## Check the formal results

Install Lean through elan. The toolchain and mathlib dependency are pinned to 4.36.0. On a fresh clone, allow network access for dependencies.

```sh
cd lean
lake exe cache get
lake build SAN
lake env lean ../audit/Coverage.lean
```

The entry point imports the 16 modules needed for the audit, including both graph endpoints. The sources were extracted from [SAN at eb6a129](https://github.com/AntEdwards14/SAN/tree/eb6a12901aa2890515aa24139bd674c0f6b389e5/lean). The numerical archive corresponds to the v0.2 study. The text files in [audit](audit/) record the original checks.

| Scope | Selected declarations |
|---|---|
| Positive realization and support | positive_basis, projected_iff |
| Group geometry and attainment | group_geometry, bestError_least |
| Three-task obstruction | proper_cost, triple_cost, violation |
| Mass certificates and thresholds | mass_iff, threshold |
| Width reversal and cycles | reversal, common_iff, odd_cycle_error |
| Gains and storage | increasing_gain, storage_switch |
| Transfer example | transfer_trace |

[Coverage.lean](audit/Coverage.lean) checks 14 imported declarations and proves a conditional scalar inequality. The general transfer theorem, norm-preserving completion, full width identity and numerical experiments remain outside this formal audit.

## Optional elasticity replication

Raw point clouds are excluded. Set DATA to a directory containing the trusted original train.npy and test.npy files. These object arrays require pickle. Use only trusted inputs and keep the SHA-256 checks in the scripts enabled. The original data distribution and redistribution rights still require confirmation.

```sh
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1
python experiments/d3_elasticity.py "$DATA/train.npy"
python experiments/d3_replication.py "$DATA" 4 main
python experiments/d3_replication.py "$DATA" 4 edge
python experiments/d3_replication.py "$DATA" 4 holdout
python experiments/d3_dense_check.py "$DATA/test.npy"
python experiments/d3_summary.py
mkdir -p figures
python mesh_plot.py "$DATA/test.npy"
```

Generated tables go to `experiments/results/part1/`. The archived tables remain unchanged. The simulations concern linear response operators on reconstructed geometries. They establish no general training or runtime guarantee.

## License and citation

The original Python code, Lean proofs and accompanying software documentation are available under the [MIT License](LICENSE). You may use, modify and distribute them, including in commercial products. Include the copyright and permission notices in copies or substantial portions of the software.

This license covers the software. It grants no additional rights to the paper, the numerical tables in `data/`, external datasets or third-party dependencies.

If you build on the results, please cite the [preprint](https://doi.org/10.5281/zenodo.25601370). If you use the software, please also record the release tag or commit hash. The paper references [commit `1d29652`](https://github.com/AntEdwards14/SAN-I/tree/1d29652989f01657ebbb2f0163a407a190430db0). Citation is voluntary under the MIT License.

```bibtex
@misc{edwards2026sani,
  author    = {Edwards, Sink},
  title     = {Soft Assignment Networks: On the Computational Role Width of Operator Families},
  year      = {2026},
  publisher = {Zenodo},
  note      = {Preprint},
  doi       = {10.5281/zenodo.25601370},
  url       = {https://doi.org/10.5281/zenodo.25601370}
}
```
