# Verification

**What was checked.** The two theorems of the introduction, every other numbered statement of the article, and the theorems that test the main statement: 78 declarations, listed in [names.txt](names.txt), with everything they depend on.

| Check | Result | Record |
|---|---|---|
| Compilation from source, one file at a time, without any earlier result; `Two.Paper`, `Two.Sanity` and `Audit` were compiled again after a later change | all 246 files accepted by the kernel of Lean 4.29.0-rc3 | [build.txt](build.txt) |
| Axioms behind the 78 declarations | `propext`, `Classical.choice`, `Quot.sound` | [axioms.txt](axioms.txt) |
| Nanoda | 64,969 declarations checked with no errors, with only these three axioms permitted | [nanoda_bin.txt](nanoda_bin.txt) |
| con-ron | 62,806 declarations accepted in verified mode | [con-ron.txt](con-ron.txt) |
| con-leche | 62,806 declarations accepted in verified mode | [con-leche.txt](con-leche.txt) |

Mathlib itself was not compiled again. The build used the compiled files of the version in [lake-manifest.json](../lake-manifest.json). The part of Mathlib on which the 78 declarations depend is contained in the export and was checked by the three further checkers.

Each line of `build.txt` contains the module, the exit code, the time and the first 16 digits of the SHA-256 value of the source file.

**The export.** It was made with [lean4export](https://github.com/leanprover/lean4export) at the commit `cb4cd708e90f35252735c662bc97b55980d780a4`:

```
lake env lean4export Two.Final Two.Paper Two.Sanity Audit -- $(cat verification/names.txt) > proof.ndjson
```

The file has 650,406,627 bytes and the SHA-256 value `87ef56d8c9170681ec0c6d19aa0622fd59eb7d6173777582ed19e3e4f3c24b85`. It is not part of this repository. The three checkers are the ones in the release 4.37.1 of Lean.

**What a proof checker cannot check.** A checker confirms that the formal statement has a proof. It does not confirm that the formal statement has the intended meaning. The statement of [`MMSE.bounded_inputs`](../lean/Two/Final.lean) is short and uses only definitions of Mathlib, so that it can be compared with the theorem directly.

**Test of the main statement.** [WithoutBound.lean](WithoutBound.lean) proves that the statement of `MMSE.bounded_inputs` becomes false if boundedness is replaced by a finite second moment. The file is compiled in the repository of the counterexample, as explained at its beginning, and it depends on the same three axioms. It is not part of the export.
