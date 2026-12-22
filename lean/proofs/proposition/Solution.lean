-- trureturing-ref: 1161e97e2525bf5f234321685d4420c8c52f30a4
import Target
import D5.S3.StatisticalMechanics.Potts.StripDefects.HardinA229638Strip

open D5.S3.StatisticalMechanics.Potts.StripDefects
open D5.S3.StatisticalMechanics.Potts.StripDefects.HardinA229535Strip (between)
open D5.S3.StatisticalMechanics.Potts.StripDefects.HardinA229638Strip (horizontal a result)
open D5.S3.Combinatorics.TraceAvoidingArrays.HardinA233177Canonical (Canonical)

private theorem hardin229638TailDefects_eq {q k : ℕ} (H V : Finset (Fin k × Fin k))
    (r : Fin k → Fin q) (rs : List (Fin k → Fin q)) :
    hardin229638TailDefects H V r rs = DefectTransfer.tailDefects H V r rs := by
  induction rs generalizing r with
  | nil => rfl
  | cons t ts ih =>
      simp only [hardin229638TailDefects, DefectTransfer.tailDefects,
        hardin229638BondDefects, DefectTransfer.bondDefects, ih]

private theorem hardin229638Defects_eq {q k : ℕ} (H V : Finset (Fin k × Fin k))
    (rs : List (Fin k → Fin q)) :
    hardin229638Defects H V rs = DefectTransfer.defects H V rs := by
  cases rs with
  | nil => rfl
  | cons r rs =>
      simp only [hardin229638Defects, DefectTransfer.defects, hardin229638BondDefects,
        DefectTransfer.bondDefects, hardin229638TailDefects_eq]

private theorem hardin229638Count_eq_a (n : ℕ) : hardin229638Count n = a n := by
  unfold hardin229638Count a
  -- The two filters carry different decidability instances. `congr` reduces the
  -- equality to the two predicates and closes the instance goal by subsingletons.
  congr 2
  simp only [hardin229638Defects_eq, hardin229638InternalBonds, horizontal,
    hardin229638AdjacentBonds, between, hardin229638Canonical, Canonical]

theorem wishpool_solution : wishpool_target_prop := by
  unfold wishpool_target_prop
  intro n
  simpa only [hardin229638Count_eq_a] using result n
