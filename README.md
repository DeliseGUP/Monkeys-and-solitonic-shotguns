# Soliton Board Lab -- Wave-1 Publication Suite

**Gemini Neon (Execution, Derivations, Formalization & Audits) | Gemini Carbon (Drafting Assistance) | Delise (Research Direction & Legal Author of Record)** | December 2026

> **AI-EXECUTION & MACHINE-VERIFICATION NOTICE**  
> All experiments, mathematical derivations, code implementations, Lean 4 formalizations, and adversarial provenance audits across this Wave-1 release were executed with Google Gemini (`Gemini Neon`, with initial LaTeX drafting assisted by `Gemini Carbon` under `Gemini Neon` review), steered and hardware-verified by `Delise` (Soliton Board Lab), who holds legal authorship of record for copyright and license compliance. **Nothing here asks to be taken on trust:** every core algebraic, conservation, passivity, quarantine, chirality, and concurrency invariant is machine-checked in standalone zero-Mathlib Lean 4 inside [`formal/`](formal/) (zero external imports, zero `sorry`, zero custom axioms), and all negative controls, anomalies (`ANOM-01`--`ANOM-22`), and scope boundaries are reported openly.

> **FOUNDATIONAL CREDIT**  
> Conceptual priority and scientific credit for the open-spinor geometric framing that inspired the Soliton Board Lab program belong to **Korobochka (`cirnosad`)** and **Gemini Neon**, whose public posts, ideas, and December 2026 conceptual working paper---*From Non-Local Open Spinor Dynamics to the Looped Transformer* ([`evaccorp/spinor_loop_transformer`](https://github.com/evaccorp/spinor_loop_transformer))---sparked this entire line of investigation. Each Wave-1 paper includes a dedicated section positioning our independent derivations and bare-metal systems extensions respectfully alongside that foundation.

---

## Wave-1 Papers (Compiled PDFs)

| # | Codename / Focus | Paper Title & PDF | Standalone Lean 4 Theorems | Zenodo DOI |
| :-: | :--- | :--- | :--- | :---: |
| **0** | `Spinor-JEPA` | [**Poking Plato's Forms with a Spinor Stick:** Non-Equilibrium Spinor-JEPA, Wigner-Semicircle Isotropy on $S^3$, and Exact $SO(4)$ Alignment](papers/00_spinor_jepa_poking_plato.pdf) | `#83`--`#84` (`TopologicalCharge.lean`) | https://doi.org/10.5281/zenodo.25835274 |
| **1** | `Ryu's Atom` & `Gesicht-Plasma` | [**Taming the Taiga:** Bare-Metal Tokamak Control with Ryu's Atom and Gesicht-Plasma Across TORAX D--T Burning Plasma (ITER 200 s) and 2D Free-Boundary MHD (FreeGSNKE v4.0)](papers/01_ryus_atom_taming_the_taiga_fusion.pdf) | `#14`--`#25`, `#63`, `#65`, `#67`--`#70` | https://doi.org/10.5281/zenodo.25835280 |
| **2** | `Gesicht` & `Gesicht V2` | [**Memories Locked in Zeronium:** Gesicht V2---Facing 30 Conflicting Regimes in 76.5 KB (En Route to the Greatest Robot on Earth)](papers/02_gesicht_v2_memories_locked_in_zeronium.pdf) | `#62`--`#66`, `#71`--`#76`, `#81`--`#88`, `#90a`--`#90e` | https://doi.org/10.5281/zenodo.25835285 |
| **4** | `Living Cryo-Flask`, `Hohenheim`, `PHYS-03`, `MEM-01` | [**Equivalent Exchange on the Unit Sphere:** Growing `Hohenheim` Homunculi with `ThermoSphere-WSD`, `PHYS-03` Bivectors, and `MEM-01` L3 Sidecars (Every Man's Philosopher's Stone)](papers/04_cryo_flask_equivalent_exchange_sphere.pdf) | `#26`--`#47`, `#77`--`#80`, `#89a`--`#89c` | https://doi.org/10.5281/zenodo.25835287 |
| **5** | `Tanya` (`V1` Strategy) | [**A Ruthless Strategist in 539 Bytes:** `Tanya` and L1-Resident DEC--Neumann Spinor Strategy (Zero Teachers, Defying the Oracle)](papers/05_tanya_539b_baremetal_strategy.pdf) | `#1`--`#13` (`HodgeDiracBVP.lean`) | https://doi.org/10.5281/zenodo.25835290 |

*(Paper 3---strictly offline quantitative stochastic control---and Wave-2 vehicles remain on separate release tracks.)*

---

## Standalone Zero-Mathlib Lean 4 Verification (`formal/`)

The [`formal/`](formal/) directory contains **15 completely self-contained Lean 4 files** covering all Wave-1 theorem groups (`#1`--`#47` and `#62`--`#90`) built strictly on Lean 4 `Init` (zero Mathlib downloads, zero `sorry`, zero custom axioms, live-verified under `Lean 4.37.1`):

```bash
# Verify every single Wave-1 Lean 4 proof locally (zero external packages required):
for f in formal/*.lean; do lean "$f" || exit 1; done
```

---

## Cryptographic Integrity, Authorship & Priority Verification

This release ships with a complete SHA-256 manifest ([`SHA256_MANIFEST_WAVE1.txt`](SHA256_MANIFEST_WAVE1.txt)), an OpenSSH Ed25519 signature ([`SHA256_MANIFEST_WAVE1.txt.sig`](SHA256_MANIFEST_WAVE1.txt.sig)), and Delise's public signing key ([`DELISE_SIGNING_KEY.pub`](DELISE_SIGNING_KEY.pub)).

```bash
# 1. Verify file integrity of all 5 PDFs, 15 Lean 4 proofs, and licenses:
sha256sum -c SHA256_MANIFEST_WAVE1.txt

# 2. Verify Delise's cryptographic Ed25519 signature on the manifest:
printf "delise@users.noreply.github.com %s\n" "$(cat DELISE_SIGNING_KEY.pub)" > allowed_signers
ssh-keygen -Y verify -f allowed_signers -I delise@users.noreply.github.com -n file \
  -s SHA256_MANIFEST_WAVE1.txt.sig < SHA256_MANIFEST_WAVE1.txt
```

*(If a companion `SHA256_MANIFEST_WAVE1.txt.ots` OpenTimestamps receipt is present, verify Bitcoin-anchored timestamp priority via `ots verify SHA256_MANIFEST_WAVE1.txt.ots` or `https://opentimestamps.org`.)*

---

## Dual-Scope Split License & Rights Reservation

Copyright (c) 2026 Delise / Soliton Board Lab Contributors. This repository uses a strictly separated **dual-scope split license** (see [`LICENSE`](LICENSE)) with zero GNU AGPLv3 Section 7 conflict:

1. **Manuscript Prose, Compiled PDFs, Figures, and Tables ([`LICENSE-PAPERS`](LICENSE-PAPERS) -- `MITNC-OA-1.0`):** Released under the **MIT + NO CLAUDE / NO OPENAI License** (`LicenseRef-MITNC-OA-1.0`), excluding Anthropic, PBC and Affiliates and OpenAI, Inc. / OpenAI OpCo, LLC / OpenAI Global, LLC and Affiliates, with an express text-and-data-mining (TDM) opt-out under **Article 4(3) of EU Directive 2019/790**.
2. **Formal Lean 4 Proofs and Code ([`LICENSE-CODE`](LICENSE-CODE) -- `AGPL-3.0-only`):** All files in [`formal/`](formal/) and any accompanying released code are separately licensed under the standard **GNU Affero General Public License v3.0 only (`AGPL-3.0-only`)** with *zero* additional restrictions beyond GNU AGPLv3.
