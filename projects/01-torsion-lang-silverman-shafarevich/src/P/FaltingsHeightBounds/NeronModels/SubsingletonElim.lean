module
public import P.FaltingsHeightBounds.NeronModels.NumberFieldHeightOneSpectrum2
public import Mathlib.Data.Nat.Choose.Sum

@[expose] public section

noncomputable section
namespace Arithmetic.AbelianHeights.Neron.LogConditionCondition

variable {L K : Type} [CommRing L] [CommRing K] [Algebra L K]

theorem powIdentity_1074 (f : K →ₗ[L] K) (n c : ℕ) (z : K) : (f ^ n) ((c : K) * z) = (c : K) * (f ^ n) z := by
  rw [← nsmul_eq_mul, map_nsmul, nsmul_eq_mul]

theorem powEqAntidiagonal_4 (D : Derivation L K K) (n : ℕ) (x y : K) :
    ((D : K →ₗ[L] K) ^ n) (x * y) = ∑ ijImpl ∈ Finset.antidiagonal n,
      (n.choose ijImpl.1 : K) * (((D : K →ₗ[L] K) ^ ijImpl.1) x * ((D : K →ₗ[L] K) ^ ijImpl.2) y) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_antidiagonal_choose_succ_mul
      (fun i j => ((D : K →ₗ[L] K) ^ i) x * ((D : K →ₗ[L] K) ^ j) y) n]
    rw [pow_succ', Module.End.mul_apply, ih, map_sum, add_comm, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ijImpl hij => ?_
    have h2 : n.choose ijImpl.2 = n.choose ijImpl.1 := by
      rw [Finset.mem_antidiagonal] at hij
      rw [← hij, Nat.choose_symm_add]
    rw [h2, pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply, ← nsmul_eq_mul, map_nsmul,
      nsmul_eq_mul, Derivation.coeFn_coe, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    ring

omit [CommRing L] [CommRing K] [Algebra L K] in
theorem finsuppMemAntidiagonal {g : ℕ} {α : Fin (g + 1) →₀ ℕ} {k : ℕ × ℕ} {p : (Fin g →₀ ℕ) × (Fin g →₀ ℕ)}
    (hk : k ∈ Finset.antidiagonal (α 0)) (hp : p ∈ Finset.antidiagonal α.tail) :
    (Finsupp.cons k.1 p.1, Finsupp.cons k.2 p.2) ∈ Finset.antidiagonal α := by
  rw [Finset.mem_antidiagonal] at hk hp ⊢
  ext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simpa using hk
  · simpa [Finsupp.tail_apply] using congrArg (· j) hp

theorem succIdentity_17 {g : ℕ} (D : Fin (g + 1) → Derivation L K K) (β : Fin (g + 1) →₀ ℕ) :
    ofFnProd D β = (D 0 : K →ₗ[L] K) ^ β 0 * ofFnProd (fun i => D i.succ) β.tail := by
  simp [ofFnProd, List.ofFn_succ, Finsupp.tail_apply]

theorem subsingletonElimInProof_6 : DerivationAntidiagonalCondition := by
  intro L K _ _ _ g
  induction g with
  | zero =>
    intro D α x y
    have : α = 0 := Subsingleton.elim _ _
    subst this
    simp [ofFnProd]
  | succ g ih =>
    intro D α x y
    classical
    rw [succIdentity_17, Module.End.mul_apply, ih, map_sum]
    simp only [powIdentity_1074, powEqAntidiagonal_4, Finset.mul_sum]
    rw [Finset.sum_comm]
    have hreImpl : ∑ p ∈ Finset.antidiagonal α, ((∏ j, (α j).choose (p.1 j) : ℕ) : K) *
        (ofFnProd D p.1 x * ofFnProd D p.2 y) =
        ∑ q ∈ Finset.antidiagonal (α 0) ×ˢ Finset.antidiagonal α.tail,
          ((∏ j, (α j).choose ((Finsupp.cons q.1.1 q.2.1 : Fin (g + 1) →₀ ℕ) j) : ℕ) : K) *
          (ofFnProd D (Finsupp.cons q.1.1 q.2.1) x * ofFnProd D (Finsupp.cons q.1.2 q.2.2) y) := by
      refine Finset.sum_nbij' (fun p => ((p.1 0, p.2 0), (p.1.tail, p.2.tail)))
        (fun q => (Finsupp.cons q.1.1 q.2.1, Finsupp.cons q.1.2 q.2.2)) ?_ ?_ ?_ ?_ ?_
      · intro p hp
        rw [Finset.mem_antidiagonal] at hp
        simp only [Finset.mem_product, Finset.mem_antidiagonal]
        refine ⟨by simpa using congrArg (· 0) hp, ?_⟩
        ext j
        simpa [Finsupp.tail_apply] using congrArg (· j.succ) hp
      · intro q hq
        rw [Finset.mem_product] at hq
        exact finsuppMemAntidiagonal hq.1 hq.2
      · intro p _
        simp [Finsupp.cons_tail]
      · intro q _
        simp [Finsupp.tail_cons]
      · intro p _
        simp [Finsupp.cons_tail]
    rw [hreImpl, Finset.sum_product]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun p _ => ?_
    simp only [succIdentity_17, Finsupp.cons_zero, Finsupp.tail_cons, Fin.prod_univ_succ,
      Finsupp.cons_succ, Finsupp.tail_apply, Module.End.mul_apply, Nat.cast_mul]
    ring

end Arithmetic.AbelianHeights.Neron.LogConditionCondition
