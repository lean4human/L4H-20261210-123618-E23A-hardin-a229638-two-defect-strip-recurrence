import Mathlib

-- A strip has no bonds within a column.
def hardin229638InternalBonds : Finset (Fin 2 × Fin 2) := ∅

-- Between consecutive columns, each row in the first is joined to each row in the next.
def hardin229638AdjacentBonds : Finset (Fin 2 × Fin 2) :=
  {(0, 0), (1, 1), (1, 0), (0, 1)}

-- Count the bonds with equal colours at both endpoints.
def hardin229638BondDefects {q k : ℕ} (bonds : Finset (Fin k × Fin k))
    (left right : Fin k → Fin q) : ℕ :=
  (bonds.filter fun e => left e.1 = right e.2).card

def hardin229638TailDefects {q k : ℕ} (internal adjacent : Finset (Fin k × Fin k)) :
    (Fin k → Fin q) → List (Fin k → Fin q) → ℕ
  | _, [] => 0
  | left, right :: rest =>
      hardin229638BondDefects adjacent left right +
        hardin229638BondDefects internal right right +
        hardin229638TailDefects internal adjacent right rest

def hardin229638Defects {q k : ℕ} (internal adjacent : Finset (Fin k × Fin k)) :
    List (Fin k → Fin q) → ℕ
  | [] => 0
  | first :: rest =>
      hardin229638BondDefects internal first first +
        hardin229638TailDefects internal adjacent first rest

-- Each smaller colour must have occurred at an earlier cell.
def hardin229638Canonical {C : Type*} [LT C] {k : ℕ} (A : C → Fin k) : Prop :=
  ∀ i b, b < A i → ∃ j, j < i ∧ A j = b

-- The order for introducing colours is row-major, even though bonds are counted by column.
def hardin229638Count (n : ℕ) : ℕ :=
  letI : DecidablePred (fun A : Fin 2 × Fin n → Fin 3 =>
    @hardin229638Canonical (Fin 2 × Fin n)
      (LinearOrder.lift' finProdFinEquiv finProdFinEquiv.injective).toLT 3 A) :=
    fun _ => by unfold hardin229638Canonical; infer_instance
  (Finset.univ.filter fun A : Fin 2 × Fin n → Fin 3 =>
    hardin229638Defects hardin229638InternalBonds hardin229638AdjacentBonds
      (List.ofFn fun j i => A (i, j)) = 2 ∧
    (@hardin229638Canonical (Fin 2 × Fin n)
      (LinearOrder.lift' finProdFinEquiv finProdFinEquiv.injective).toLT 3 A)).card

-- The index n + 7 runs through every column count at least seven.
def wishpool_target_prop : Prop :=
  ∀ n : ℕ,
    (hardin229638Count (n + 7) : ℤ) =
      6 * hardin229638Count (n + 6) - 6 * hardin229638Count (n + 5) -
        16 * hardin229638Count (n + 4) + 12 * hardin229638Count (n + 3) +
        24 * hardin229638Count (n + 2) + 8 * hardin229638Count (n + 1)
