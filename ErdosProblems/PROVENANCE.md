# Kneser dependency — provenance
The two Lean sources in Erdos13/ are copied unchanged from the public Apache-2.0-licensed source files in plby/lean-proofs, commit 8822f7ddef30fadbd92e1c6ab4ed897af356af5e, src/latest/ErdosProblems/Erdos13/. Original headers credit Mantas Bakšys and Yaël Dillies, copyright 2023; the public formalization of Bedert's theorem adapted the files to Lean 4.33.0. The full Apache-2.0 license text is retained from the original authors' cam-combi project. No attribution of those proofs to Poletti is intended.

Pinned upstream source URLs:
- https://github.com/plby/lean-proofs/blob/8822f7ddef30fadbd92e1c6ab4ed897af356af5e/src/latest/ErdosProblems/Erdos13/Erdos13MulStab.lean (git blob 7cccf5fd0cd011f07350cd7817c33078e6c97109)
- https://github.com/plby/lean-proofs/blob/8822f7ddef30fadbd92e1c6ab4ed897af356af5e/src/latest/ErdosProblems/Erdos13/Erdos13Kneser.lean (git blob 331fb9966d2ea8e9c2e6efb1655ce657da1a6e54)
- Original project https://github.com/YaelDillies/cam-combi, Apache-2.0. The historical 2023 source contained an admitted quotient lemma; the newer public Bedert-formalization source contains no explicit sorry/admit. The actual transitive axiom closure of the latter has been checked in the local proof development.
- Formal Conjectures reference: https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/13.lean.

Jordan's general E13 proof: https://conjectures.io/results/508d0713-66a9-4569-9161-a347994d2807, certified 2026-12-04. Its mathematical method is acknowledged in Paper 1. No code from that submission is copied here; we have not established permission to redistribute its code. We use independently licensed Kneser modules instead.

Local port/verification: Lean 4.33.1; mathlib pin 0df444a360eaa60ab8c11dca51a86af692955474. The same unmodified upstream modules were subsequently accepted in Lean 4.35.0-rc2 with Mathlib 065356127b1dc0016f66b7283ce0ce2c4055aa55. The audited Kneser theorem uses only propext, Classical.choice and Quot.sound.
