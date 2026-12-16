import P.EffectiveAbelianVarieties.HermiteReduction.IsCompactDomainCondition
import P.EffectiveAbelianVarieties.QExpansionSystems.TermIsOfFinOrder
import P.EffectiveAbelianVarieties.ThetaNullHeights.ExponentIdentity

namespace ExplicitAbelianVarieties

open ThetaCharacteristics.K Arithmetic.AbelianHeights MvPolynomial QExpansionSystems

variable {g M : ℕ}

private theorem hasSumGtSum_3 {Λ D : Type} {f : Λ → ℂ} {a : ℂ} (h : HasSum f a) (n : Λ → D) (s : D → Finset Λ)
    (h1 : ∀ d, ∀ v ∈ s d, n v = d) (h2 : ∀ v, v ∉ s (n v) → f v = 0) : HasSum (fun d => ∑ v ∈ s d, f v) a := by
  refine ((Equiv.sigmaFiberEquiv n).hasSum_iff.2 h).sigma fun d => ?_
  refine (hasSum_subtype_iff_indicator (s := {v | n v = d}) (f := f)).2 ?_
  rw [← Finset.sum_congr rfl fun v hvImpl => Set.indicator_of_mem (s := {v | n v = d}) (h1 d v hvImpl) f]
  refine hasSum_sum_of_ne_finset_zero fun v hvImpl => Set.indicator_apply_eq_zero.2 fun e => h2 v ?_
  rwa [show n v = d from e]

private theorem toNatEqPow_5 (hM : M ≠ 0) (N : ℤ) :
    ex (2 / M ^ 2) ^ (N % (M : ℤ) ^ 2).toNat = ex (2 * N / M ^ 2) := by
  have hM' : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM
  have h0 : ((M : ℤ) ^ 2) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 hM)
  have h1 : (((N % (M : ℤ) ^ 2).toNat : ℕ) : ℂ) = N - M ^ 2 * (N / (M : ℤ) ^ 2 : ℤ) := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg (Int.emod_nonneg N h0), Int.emod_def]
    push_cast
    rfl
  rw [ex, ← Complex.exp_nat_mul, h1, ← mul_one (Complex.exp _), ← mulEqOne_10 (N / (M : ℤ) ^ 2), ex, ex,
    ← Complex.exp_add]
  congr 1
  field_simp
  ring

private theorem degreeBoundInProof_8 (v : Fin g → ℤ) (i : Fin g) : |v i| ≤ (kindInProof v).degree := by
  have h : (v i + v i).natAbs ^ 2 ≤ (kindInProof v).degree := Finsupp.le_degree s(i, i) (kindInProof v)
  have h2 := (Nat.le_self_pow two_ne_zero _).trans h
  rw [Int.abs_eq_natAbs]
  omega

theorem powGt_8 (hM : M ≠ 0) (b : CharZeroDerivationRankGermData g M) : SummableExpCondition {ξ | subringMvPolynomial (matrixInProof_94 M ξ)}
    (mvPowerSeries_10 M (ex (2 / M ^ 2)) b) fun ξ => expInProof M (matrixInProof_94 M ξ) b := by
  intro ξ hξ
  have hM' : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM
  let v : (Fin g → ℤ) → Fin g → ℤ := fun l i => M * l i + (b.1 i : ℕ)
  let c : (Fin g → ℤ) → ℂ := fun x => ex (2 / M ^ 2) ^ ((∑ i, x i * (b.2 i : ℕ)) % (M : ℤ) ^ 2).toNat
  let F : (Fin g → ℤ) → ℂ := fun x =>
    if ∀ i, (M : ℤ) ∣ x i - (b.1 i : ℕ) then c x * expInProof_13 (kindInProof x) ξ else 0
  have hvImpl : ∀ l i, (M : ℂ) * mvPolynomialPolynomial_4 (mvPolynomialEqAeval b) l i = v l i := fun l i => by
    simp only [mvPolynomialPolynomial_4, mvPolynomialEqAeval, v]
    push_cast
    field_simp
  have hinj : Function.Injective v := fun l l' h => funext fun i =>
    mul_left_cancel₀ (Nat.cast_ne_zero.2 hM : (M : ℤ) ≠ 0) (add_right_cancel (congrFun h i))
  have htermImpl : ∀ l, phaseInProof_2 b * term (matrixInProof_94 M ξ) (mvPolynomialEqAeval b) l = F (v l) := fun l => by
    have hd : ∀ i, (M : ℤ) ∣ v l i - (b.1 i : ℕ) := fun i => ⟨l i, add_sub_cancel_right _ _⟩
    simp only [F, c, ite_eq_left hd]
    rw [toNatEqPow_5 hM, term, sumIdentity_67 (hvImpl l), addEqMul_2, mul_left_comm, mul_comm, phaseInProof_2,
      ← addEqMul_2]
    congr 2
    simp only [dotProduct, ofRealIdentity, mvPolynomialEqAeval, v, Finset.mul_sum, Finset.sum_div, ← Finset.sum_add_distrib, Int.cast_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    push_cast
    field_simp
    ring
  have h1 : HasSum (F ∘ v) (expInProof M (matrixInProof_94 M ξ) b) := by
    have h := (summableGtElim hξ.2 (mvPolynomialEqAeval b) none).of_norm.hasSum.mul_left (phaseInProof_2 b)
    rw [mulIdentity_20 hξ.1, ← intermediateFieldIdentity_3 hξ.1]
    simpa only [Option.elim_none, one_mul, elimIdentity_2, Function.comp_def, ← htermImpl] using h
  have h2 : HasSum F (expInProof M (matrixInProof_94 M ξ) b) := (hinj.hasSum_iff fun x hx => ite_eq_right fun hd => by
    choose l hl using hd
    exact hx ⟨l, funext fun i => (sub_eq_iff_eq_add.1 (hl i)).symm⟩).1 h1
  have hexpImpl : ∀ {d : Sym2 (Fin g) →₀ ℕ} {x : Fin g → ℤ}, (∀ i j, d s(i, j) = (x i + x j).natAbs ^ 2) →
      kindInProof x = d := fun h => Finsupp.ext fun s => Sym2.ind (fun i j => (h i j).symm) s
  have h3 := hasSumGtSum_3 h2 kindInProof (fun d => {x ∈ Fintype.piFinset fun _ : Fin g =>
      Finset.Icc (-d.degree : ℤ) d.degree | (∀ i, (M : ℤ) ∣ x i - (b.1 i : ℕ)) ∧
        ∀ i j, d s(i, j) = (x i + x j).natAbs ^ 2})
    (fun d x hx => hexpImpl (Finset.mem_filter.1 hx).2.2) fun x hx => ite_eq_right fun hd => hx
      (Finset.mem_filter.2 ⟨Fintype.mem_piFinset.2 fun i => Finset.mem_Icc.2 (abs_le.1 (degreeBoundInProof_8 x i)),
        hd, fun _ _ => rfl⟩)
  convert h3 using 2 with d
  rw [MvPowerSeries.coeff_apply, mvPowerSeries_10, Finset.sum_mul]
  refine Finset.sum_congr rfl fun x hx => ?_
  obtain ⟨-, hd, he⟩ := Finset.mem_filter.1 hx
  simp only [F, c, ite_eq_left hd, hexpImpl he]

end ExplicitAbelianVarieties
