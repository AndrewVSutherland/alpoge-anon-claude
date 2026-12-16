module
public import P.DiophantineApplications.PowerSeriesAtPoints.ResidualByPow

@[expose] public section

noncomputable section
namespace Corollaries.Curves
open Finset

variable {k K : Type} [Field k] [Field K] [Algebra k K] {𝓑 : MatrixIsSymmHermiteHermiteData k K} {ι : Type} [DecidableEq ι]
  {P : PadicAlgClCondition 𝓑.D (𝓑.CardCarrier ⊕ ι)} {Y : EtaleCoordinatesCoordConstPrimesData P}

private lemma sMembership_55 (S : Subalgebra P.L Y.E) (q : ℚ) {g : Y.E} (hg : g ∈ S) : q • g ∈ S := by
  have h : q • g = (q : P.L) • g := by
    rw [Rat.smul_def, Algebra.smul_def, map_ratCast]
  rw [h]
  exact S.smul_mem hg _

private lemma unfoldIterate (l : ι) (n : ℕ) {p : Y.E → Prop} (hpd : ∀ g, p g → p (Y.pd (.inr l) g))
    (hq : ∀ (q : ℚ) g, p g → p (q • g))
    (h0 : p (Y.kernel (.inr l) - ∑ j, inlIdentityInr P l j • Y.kernel (.inl j))) : p (Y.valuationEqOne_2 l n) := by
  unfold EtaleCoordinatesCoordConstPrimesData.valuationEqOne_2
  exact hq _ _ (Function.Iterate.rec p h0 hpd n)

private lemma oMembership_2 (S : Subalgebra P.L Y.E) (l : ι) (n : ℕ) (hst : ∀ f ∈ S, Y.pd (.inr l) f ∈ S)
    (hl : Y.kernel (.inr l) ∈ S) (hj : ∀ j, Y.kernel (.inl j) ∈ S) : Y.valuationEqOne_2 l n ∈ S :=
  unfoldIterate l n (p := (· ∈ S)) hst (fun q _ hg => sMembership_55 S q hg)
    (S.sub_mem hl (S.sum_mem fun j _ => S.smul_mem (hj j) _))

private lemma kernelMembership_2 (𝒪 : primeAlgebraicNumbers Y) {p q : 𝓑.CardCarrier ⊕ ι} (h : q ≠ p) : Y.kernel q ∈ 𝒪.O (𝒪.pt p) :=
  𝒪.hKernelMembership q _ (fun e => h (𝒪.pt.injective e).symm) (𝒪.valueNeZero_101 p)

private lemma aevalIffMembership_5 (𝒪 : primeAlgebraicNumbers Y) (p q : 𝓑.CardCarrier ⊕ ι) :
    Y.aevalIff_4 p * Y.kernel q ∈ 𝒪.O (𝒪.pt p) := by
  by_cases h : q = p
  · subst h
    have e : Y.aevalIff_4 q * Y.kernel q = Y.aevalIff_4 q * (Y.kernel q - (Y.aevalIff_4 q)⁻¹) + 1 := by
      rw [mul_sub, mul_inv_cancel₀ (𝒪.hAevalIffNeZero q)]; ring
    rw [e]
    exact add_mem (mul_mem (𝒪.localRingMembership_2 q) (𝒪.hKernelMembership_2 q)) (one_mem _)
  · exact mul_mem (𝒪.localRingMembership_2 p) (kernelMembership_2 𝒪 h)

private lemma inrIdentity_75 (i : ι) : Y.pd (.inr i) (Y.aevalIff_4 (.inr i)) = -1 := by
  simp [EtaleCoordinatesCoordConstPrimesData.aevalIff_4, Y.hValueEqZero_5, Y.hAlgebraMapIdentity_2, P.hEqInProof, 𝓑.hOneIdentity]

private lemma inrEqZero_6 (i : ι) (j : 𝓑.CardCarrier) : Y.pd (.inr i) (Y.aevalIff_4 (.inl j)) = 0 := by
  simp [EtaleCoordinatesCoordConstPrimesData.aevalIff_4, Y.hValueEqZero_5, Y.hAlgebraMapIdentity_2, P.hEqInProof]

private lemma powEqAntidiagonal (D : Derivation k Y.E Y.E) (n : ℕ) (a b : Y.E) :
    (⇑D)^[n] (a + b) = (⇑D)^[n] a + (⇑D)^[n] b := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [Function.iterate_succ_apply', ih, map_add]

private lemma inrEqFactorial (i : ι) (n : ℕ) :
    (Y.pd (.inr i))^[n] (Y.aevalIff_4 (.inr i))⁻¹ = n.factorial • (Y.aevalIff_4 (.inr i))⁻¹ ^ (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, map_nsmul, Derivation.leibniz_pow, Derivation.leibniz_inv,
      inrIdentity_75]
    simp only [Nat.factorial_succ, smul_eq_mul, nsmul_eq_mul, Nat.cast_mul, Nat.add_sub_cancel, Nat.cast_succ]
    ring

private lemma matrixNeZero_25 [CharZero k] (hF : CharZeroLinearIndependentCondition) (hG : DerivationLinearIndependentCondition) :
    (Matrix.of fun j b => inlIdentity P (.inl j) b).det ≠ 0 :=
  hG k K 𝓑.D (𝓑.CardCarrier ⊕ ι) 𝓑.CardCarrier P ⟨Sum.inl, Sum.inl_injective⟩ 𝓑.s (hF k K 𝓑).1

private lemma matrixIdentity_550 (l : ι) (j : 𝓑.CardCarrier) :
    inlIdentityInr P l j = Matrix.vecMul (inlIdentity P (.inr l)) (Matrix.of fun j b => inlIdentity P (.inl j) b)⁻¹ j := by
  simp only [inlIdentityInr, Matrix.vecMul, dotProduct]
  refine sum_congr rfl fun a _ => ?_
  congr 1
  simp [aevalIff_8, P.hEqInProof, 𝓑.hOneIdentity]

private lemma inlIdentityIdentity_21 [CharZero k] (hF : CharZeroLinearIndependentCondition) (hG : DerivationLinearIndependentCondition) (l : ι) :
    ∑ j, inlIdentityInr P l j • inlIdentity P (.inl j) = inlIdentity P (.inr l) := by
  have h : Matrix.vecMul (Matrix.vecMul (inlIdentity P (.inr l)) (Matrix.of fun j b => inlIdentity P (.inl j) b)⁻¹)
      (Matrix.of fun j b => inlIdentity P (.inl j) b) = inlIdentity P (.inr l) := by
    rw [Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (matrixNeZero_25 hF hG)),
      Matrix.vecMul_one]
  funext b
  rw [← congrFun h b]
  simp [Matrix.vecMul, dotProduct, matrixIdentity_550, Finset.sum_apply]

private lemma sumEqFinsupp_5 {M : Type} [AddCommGroup M] [Module P.L M] (v : 𝓑.CardCarrier ⊕ ι → M)
    (r : 𝓑.CardCarrier ⊕ ι →₀ P.L) : (r.sum fun p c => c • v p) = Finsupp.linearCombination P.L v r :=
  (Finsupp.linearCombination_apply _ _).symm

private lemma kernelMemInf [CharZero k] (hF : CharZeroLinearIndependentCondition) (hG : DerivationLinearIndependentCondition) (𝒪 : primeAlgebraicNumbers Y) (l : ι) :
    Y.kernel (.inr l) - ∑ j, inlIdentityInr P l j • Y.kernel (.inl j) ∈ 𝒪.O 𝒪.inf := by
  have h := 𝒪.hSumIff (Finsupp.single (.inr l) 1 - ∑ j, Finsupp.single (.inl j) (inlIdentityInr P l j))
  rw [sumEqFinsupp_5, sumEqFinsupp_5] at h
  simp only [map_sub, map_sum, Finsupp.linearCombination_single, one_smul] at h
  exact h.2 (sub_eq_zero.mpr (inlIdentityIdentity_21 hF hG l).symm)

private lemma inrMembership_7 (𝒪 : primeAlgebraicNumbers Y) (l : ι) (n : ℕ) (i : ι) :
    Y.aevalIffInr l n i ∈ 𝒪.O (𝒪.pt (.inr i)) := by
  have hj : ∀ j, Y.kernel (.inl j) ∈ 𝒪.O (𝒪.pt (.inr i)) := fun j => kernelMembership_2 𝒪 Sum.inl_ne_inr
  by_cases hl : l = i
  · subst hl
    set A := Y.kernel (.inr l) - (Y.aevalIff_4 (.inr l))⁻¹ - ∑ j, inlIdentityInr P l j • Y.kernel (.inl j)
    have hA : (Y.pd (.inr l))^[n] A ∈ 𝒪.O (𝒪.pt (.inr l)) :=
      Function.Iterate.rec (· ∈ 𝒪.O (𝒪.pt (.inr l)))
        (sub_mem (𝒪.hKernelMembership_2 _) (sum_mem fun j _ => Subalgebra.smul_mem _ (hj j) _))
        (fun g hg => 𝒪.intermediateFieldAlgebraicNumbers _ _ g hg) n
    have key : Y.aevalIffInr l n l = ((n.factorial : ℚ)⁻¹) • (Y.pd (.inr l))^[n] A := by
      have hs : Y.kernel (.inr l) - ∑ j, inlIdentityInr P l j • Y.kernel (.inl j) = A + (Y.aevalIff_4 (.inr l))⁻¹ := by
        simp only [A]; abel
      simp only [EtaleCoordinatesCoordConstPrimesData.aevalIffInr, ↓reduceIte]
      unfold EtaleCoordinatesCoordConstPrimesData.valuationEqOne_2
      rw [hs, powEqAntidiagonal, inrEqFactorial, smul_add, ← Nat.cast_smul_eq_nsmul ℚ, smul_smul,
        inv_mul_cancel₀ (by exact_mod_cast n.factorial_ne_zero), one_smul, add_sub_cancel_right]
    rw [key]
    exact sMembership_55 _ _ hA
  · have e : Y.aevalIffInr l n i = Y.valuationEqOne_2 l n := by simp [EtaleCoordinatesCoordConstPrimesData.aevalIffInr, hl]
    rw [e]
    exact oMembership_2 _ l n (fun f hf => 𝒪.intermediateFieldAlgebraicNumbers _ _ f hf) (kernelMembership_2 𝒪 (by simpa using hl)) hj

private lemma infUnfoldIterateMem [CharZero k] (hF : CharZeroLinearIndependentCondition) (hG : DerivationLinearIndependentCondition) (𝒪 : primeAlgebraicNumbers Y) (l : ι) (n : ℕ)
    (v : 𝒪.Λ) (hvImpl : v ∉ Set.range 𝒪.pt) : Y.valuationEqOne_2 l n ∈ 𝒪.O v := by
  by_cases hinf : v = 𝒪.inf
  · subst hinf
    exact unfoldIterate l n (p := (· ∈ 𝒪.O 𝒪.inf)) (fun f hf => 𝒪.intermediateFieldAlgebraicNumbers _ _ f hf)
      (fun q _ hg => sMembership_55 _ q hg) (kernelMemInf hF hG 𝒪 l)
  · have hk : ∀ p, Y.kernel p ∈ 𝒪.O v := fun p => 𝒪.hKernelMembership p v (fun e => hvImpl ⟨p, e.symm⟩) hinf
    exact oMembership_2 _ l n (fun f hf => 𝒪.intermediateFieldAlgebraicNumbers _ _ f hf) (hk _) (fun j => hk _)

private lemma aevalIffMemInl_3 (𝒪 : primeAlgebraicNumbers Y) (l : ι) (j : 𝓑.CardCarrier) :
    Y.valuationEqOne_2 l 0 + inlIdentityInr P l j • (Y.aevalIff_4 (.inl j))⁻¹ ∈ 𝒪.O (𝒪.pt (.inl j)) := by
  have e : Y.valuationEqOne_2 l 0 + inlIdentityInr P l j • (Y.aevalIff_4 (.inl j))⁻¹ = Y.kernel (.inr l) -
      ∑ j' ∈ univ.erase j, inlIdentityInr P l j' • Y.kernel (.inl j') -
      inlIdentityInr P l j • (Y.kernel (.inl j) - (Y.aevalIff_4 (.inl j))⁻¹) := by
    simp only [EtaleCoordinatesCoordConstPrimesData.valuationEqOne_2, Nat.factorial_zero, Nat.cast_one, inv_one, one_smul, Function.iterate_zero, id]
    rw [← add_sum_erase _ _ (mem_univ j), smul_sub]
    abel
  rw [e]
  refine sub_mem (sub_mem (kernelMembership_2 𝒪 Sum.inr_ne_inl) (sum_mem fun j' hj' => Subalgebra.smul_mem _ ?_ _))
    (Subalgebra.smul_mem _ (𝒪.hKernelMembership_2 _) _)
  exact kernelMembership_2 𝒪 (by simpa using ne_of_mem_erase hj')

private lemma aevalIffMemInl (𝒪 : primeAlgebraicNumbers Y) (l : ι) (n : ℕ) (j : 𝓑.CardCarrier) :
    Y.aevalIff_4 (.inl j) * Y.valuationEqOne_2 l n ∈ 𝒪.O (𝒪.pt (.inl j)) := by
  refine unfoldIterate l n (p := fun g => Y.aevalIff_4 (.inl j) * g ∈ 𝒪.O (𝒪.pt (.inl j))) (fun g hg => ?_)
    (fun q g hg => ?_) ?_
  · have e : Y.aevalIff_4 (.inl j) * Y.pd (.inr l) g = Y.pd (.inr l) (Y.aevalIff_4 (.inl j) * g) := by
      rw [Derivation.leibniz, inrEqZero_6, smul_zero, add_zero, smul_eq_mul]
    rw [e]
    exact 𝒪.intermediateFieldAlgebraicNumbers _ _ _ hg
  · rw [mul_smul_comm]
    exact sMembership_55 _ q hg
  · rw [mul_sub, mul_sum]
    refine sub_mem (aevalIffMembership_5 𝒪 _ _) (sum_mem fun j' _ => ?_)
    rw [mul_smul_comm]
    exact Subalgebra.smul_mem _ (aevalIffMembership_5 𝒪 _ _) _

private lemma fMemRange_3 (𝒪 : primeAlgebraicNumbers Y) (p : 𝓑.CardCarrier ⊕ ι) : ∀ (m : ℕ) (F : Y.E), F ∈ 𝒪.O (𝒪.pt p) →
    (F - ∑ k ∈ range m, 𝒪.coeff p k F • Y.aevalIff_4 p ^ k) / Y.aevalIff_4 p ^ m ∈ 𝒪.O (𝒪.pt p)
  | 0, F, hF => by simpa using hF
  | m + 1, F, hF => by
    have hNeInProof := 𝒪.hAevalIffNeZero p
    set c := 𝒪.coeff p 0 F
    have hc : algebraMap P.L Y.E c ∈ 𝒪.O (𝒪.pt p) := Subalgebra.algebraMap_mem _ c
    have hFc : F - algebraMap P.L Y.E c ∈ 𝒪.O (𝒪.pt p) := sub_mem hF hc
    have hsub : (⟨_, hFc⟩ : 𝒪.O (𝒪.pt p)) = ⟨F, hF⟩ - algebraMap P.L _ c := Subtype.ext rfl
    have hPowerSeriesIdentity_24 : PowerSeries.constantCoeff (𝒪.powerSeriesEqTeichmuller p ⟨_, hFc⟩) = 0 := by
      rw [hsub, map_sub, AlgHom.commutes, PowerSeries.algebraMap_apply, map_sub, PowerSeries.constantCoeff_C]
      simp [c, primeAlgebraicNumbers.coeff, hF]
    set G := (F - algebraMap P.L Y.E c) / Y.aevalIff_4 p
    have hG : G ∈ 𝒪.O (𝒪.pt p) := 𝒪.div_mem p ⟨_, hFc⟩ hPowerSeriesIdentity_24
    have hmul : (⟨G, hG⟩ : 𝒪.O (𝒪.pt p)) * ⟨_, 𝒪.localRingMembership_2 p⟩ = ⟨F, hF⟩ - algebraMap P.L _ c :=
      Subtype.ext (by simp [G, div_mul_cancel₀ _ hNeInProof])
    have hcoeff : ∀ k, 𝒪.coeff p k G = 𝒪.coeff p (k + 1) F := by
      intro k
      have h := congrArg (fun φ => PowerSeries.coeff (k + 1) φ) (congrArg (𝒪.powerSeriesEqTeichmuller p) hmul)
      simp only [map_mul, 𝒪.hPowerSeriesIdentity, PowerSeries.coeff_succ_mul_X, map_sub, AlgHom.commutes,
        PowerSeries.algebraMap_apply, PowerSeries.coeff_C, Nat.succ_ne_zero, ↓reduceIte, sub_zero] at h
      simp only [primeAlgebraicNumbers.coeff, hG, hF, ↓reduceDIte]
      simpa using h
    have ih := fMemRange_3 𝒪 p m G hG
    simp only [hcoeff] at ih
    have e : (F - ∑ k ∈ range (m + 1), 𝒪.coeff p k F • Y.aevalIff_4 p ^ k) / Y.aevalIff_4 p ^ (m + 1) =
        (G - ∑ k ∈ range m, 𝒪.coeff p (k + 1) F • Y.aevalIff_4 p ^ k) / Y.aevalIff_4 p ^ m := by
      have hnum : F - (∑ k ∈ range m, 𝒪.coeff p (k + 1) F • Y.aevalIff_4 p ^ (k + 1) + algebraMap P.L Y.E c) =
          Y.aevalIff_4 p * (G - ∑ k ∈ range m, 𝒪.coeff p (k + 1) F • Y.aevalIff_4 p ^ k) := by
        rw [mul_sub, mul_sum]
        simp only [mul_smul_comm, ← pow_succ', G, mul_div_cancel₀ _ hNeInProof]
        abel
      rw [sum_range_succ', pow_zero, ← Algebra.algebraMap_eq_smul_one, hnum, pow_succ', mul_div_mul_left _ _ hNeInProof]
    rw [e]
    exact ih

private lemma sumMemRange_17 (𝒪 : primeAlgebraicNumbers Y) (i : ι) (m : ℕ) (f : Y.E)
    (hf : Y.aevalIff_4 (.inr i) ^ m * f ∈ 𝒪.O (𝒪.pt (.inr i))) :
    f - ∑ n ∈ range m, 𝒪.coeff (.inr i) (m - 1 - n) (Y.aevalIff_4 (.inr i) ^ m * f) • (Y.aevalIff_4 (.inr i))⁻¹ ^ (n + 1)
      ∈ 𝒪.O (𝒪.pt (.inr i)) := by
  have hNeInProof := 𝒪.hAevalIffNeZero (.inr i)
  have h := fMemRange_3 𝒪 (.inr i) m _ hf
  set a := fun k => 𝒪.coeff (.inr i) k (Y.aevalIff_4 (.inr i) ^ m * f)
  have e : ∑ n ∈ range m, a (m - 1 - n) • (Y.aevalIff_4 (.inr i))⁻¹ ^ (n + 1) =
      ∑ k ∈ range m, a k • Y.aevalIff_4 (.inr i) ^ k / Y.aevalIff_4 (.inr i) ^ m := by
    rw [← sum_range_reflect]
    refine sum_congr rfl fun k hk => ?_
    have hk' : k < m := mem_range.mp hk
    have h1 : m - 1 - (m - 1 - k) = k := by omega
    have h2 : m - 1 - k + 1 = m - k := by omega
    rw [h1, h2, smul_div_assoc, inv_pow, pow_sub₀ _ hNeInProof hk'.le]
    field_simp
  rw [e, ← sum_div, ← mul_div_cancel_left₀ f (pow_ne_zero m hNeInProof), ← sub_div]
  simpa [a] using h

private lemma fEqAlgebraMap_3 [CharZero k] (hF : CharZeroLinearIndependentCondition) (hG : DerivationLinearIndependentCondition) (𝒪 : primeAlgebraicNumbers Y) (I : Finset ι) (m : ℕ)
    (f : Y.E) (hvImpl : ∀ v, v ∉ Set.range 𝒪.pt → f ∈ 𝒪.O v)
    (hq : ∀ j, Y.aevalIff_4 (.inl j) * f ∈ 𝒪.O (𝒪.pt (.inl j))) (hout : ∀ i ∉ I, f ∈ 𝒪.O (𝒪.pt (.inr i)))
    (hinImpl : ∀ i ∈ I, Y.aevalIff_4 (.inr i) ^ m * f ∈ 𝒪.O (𝒪.pt (.inr i))) : ∃ c : P.L, f = algebraMap P.L Y.E c +
      ∑ i ∈ I, ∑ n ∈ range m, 𝒪.coeff (.inr i) (m - 1 - n) (Y.aevalIff_4 (.inr i) ^ m * f) • Y.valuationEqOne_2 i n := by
  set a : ι → ℕ → P.L := fun i n => 𝒪.coeff (.inr i) (m - 1 - n) (Y.aevalIff_4 (.inr i) ^ m * f)
  set g := f - ∑ i ∈ I, ∑ n ∈ range m, a i n • Y.valuationEqOne_2 i n with hg
  have valuationWithZero_4 : ∀ i i' n, i' ≠ i → Y.valuationEqOne_2 i' n ∈ 𝒪.O (𝒪.pt (.inr i)) := fun i i' n h => by
    have e : Y.aevalIffInr i' n i = Y.valuationEqOne_2 i' n := by simp [EtaleCoordinatesCoordConstPrimesData.aevalIffInr, h]
    exact e ▸ inrMembership_7 𝒪 i' n i
  have hgx : ∀ i, g ∈ 𝒪.O (𝒪.pt (.inr i)) := by
    intro i
    by_cases hi : i ∈ I
    · have e : g = (f - ∑ n ∈ range m, a i n • (Y.aevalIff_4 (.inr i))⁻¹ ^ (n + 1)) -
          ∑ n ∈ range m, a i n • Y.aevalIffInr i n i - ∑ i' ∈ I.erase i, ∑ n ∈ range m, a i' n • Y.valuationEqOne_2 i' n := by
        rw [hg, ← add_sum_erase _ _ hi]
        simp only [EtaleCoordinatesCoordConstPrimesData.aevalIffInr, ↓reduceIte, smul_sub, sum_sub_distrib]
        abel
      rw [e]
      refine sub_mem (sub_mem (sumMemRange_17 𝒪 i m f (hinImpl i hi))
        (sum_mem fun n _ => Subalgebra.smul_mem _ (inrMembership_7 𝒪 i n i) _))
        (sum_mem fun i' hi' => sum_mem fun n _ => Subalgebra.smul_mem _ (valuationWithZero_4 i i' n (ne_of_mem_erase hi')) _)
    · exact sub_mem (hout i hi) (sum_mem fun i' hi' => sum_mem fun n _ =>
        Subalgebra.smul_mem _ (valuationWithZero_4 i i' n (fun e => hi (e ▸ hi'))) _)
  have hgvImpl : ∀ v, v ∉ Set.range 𝒪.pt → g ∈ 𝒪.O v := fun v h =>
    sub_mem (hvImpl v h) (sum_mem fun i _ => sum_mem fun n _ =>
      Subalgebra.smul_mem _ (infUnfoldIterateMem hF hG 𝒪 i n v h) _)
  have hgq : ∀ j, Y.aevalIff_4 (.inl j) * g ∈ 𝒪.O (𝒪.pt (.inl j)) := by
    intro j
    rw [hg, mul_sub, mul_sum]
    refine sub_mem (hq j) (sum_mem fun i _ => ?_)
    rw [mul_sum]
    refine sum_mem fun n _ => ?_
    rw [mul_smul_comm]
    exact Subalgebra.smul_mem _ (aevalIffMemInl 𝒪 i n j) _
  set r : 𝓑.CardCarrier → P.L := fun j => 𝒪.coeff (.inl j) 0 (Y.aevalIff_4 (.inl j) * g)
  set h := g - ∑ j, r j • Y.kernel (.inl j) with hh
  have hfin : ∀ l, l ≠ 𝒪.inf → h ∈ 𝒪.O l := by
    intro l hl
    by_cases hr : l ∈ Set.range 𝒪.pt
    · obtain ⟨p, rfl⟩ := hr
      cases p with
      | inr i => exact sub_mem (hgx i) (sum_mem fun j _ => Subalgebra.smul_mem _ (kernelMembership_2 𝒪 Sum.inl_ne_inr) _)
      | inl j =>
        have h1 := fMemRange_3 𝒪 (.inl j) 1 _ (hgq j)
        have e : h = (Y.aevalIff_4 (.inl j) * g - ∑ k ∈ range 1, 𝒪.coeff (.inl j) k (Y.aevalIff_4 (.inl j) * g) •
            Y.aevalIff_4 (.inl j) ^ k) / Y.aevalIff_4 (.inl j) ^ 1 - r j • (Y.kernel (.inl j) - (Y.aevalIff_4 (.inl j))⁻¹) -
            ∑ j' ∈ univ.erase j, r j' • Y.kernel (.inl j') := by
          have hNeInProof := 𝒪.hAevalIffNeZero (.inl j)
          rw [hh, ← add_sum_erase _ _ (mem_univ j)]
          simp only [sum_range_one, pow_zero, pow_one, sub_div, mul_div_cancel_left₀ _ hNeInProof, smul_sub, r]
          rw [smul_div_assoc, one_div]
          abel
        rw [e]
        refine sub_mem (sub_mem h1 (Subalgebra.smul_mem _ (𝒪.hKernelMembership_2 _) _)) (sum_mem fun j' hj' => ?_)
        exact Subalgebra.smul_mem _ (kernelMembership_2 𝒪 (by simpa using ne_of_mem_erase hj')) _
    · exact sub_mem (hgvImpl l hr) (sum_mem fun j _ =>
        Subalgebra.smul_mem _ (𝒪.hKernelMembership _ l (fun e => hr ⟨_, e.symm⟩) hl) _)
  have hinf : 𝒪.inf ∉ Set.range 𝒪.pt := fun ⟨p, hp⟩ => 𝒪.valueNeZero_101 p hp
  have hlc : Finsupp.linearCombination P.L Y.kernel (∑ j, Finsupp.single (.inl j) (r j)) =
      ∑ j, r j • Y.kernel (.inl j) := by
    simp only [map_sum, Finsupp.linearCombination_single]
  obtain ⟨c, hc⟩ := 𝒪.inf_split (∑ j, Finsupp.single (.inl j) (r j)) h hfin
    (by rw [sumEqFinsupp_5, hlc, hh, add_sub_cancel]; exact hgvImpl _ hinf)
  have periodPair := (𝒪.hSumIff (∑ j, Finsupp.single (.inl j) (r j))).1 (by
    rw [sumEqFinsupp_5, hlc]
    have e : ∑ j, r j • Y.kernel (.inl j) = g - algebraMap P.L Y.E c := by rw [hc, hh]; abel
    rw [e]
    exact sub_mem (hgvImpl _ hinf) (Subalgebra.algebraMap_mem _ c))
  rw [sumEqFinsupp_5] at periodPair
  simp only [map_sum, Finsupp.linearCombination_single] at periodPair
  have hr0 : r = 0 := by
    have hM : Matrix.vecMul r (Matrix.of fun j b => inlIdentity P (.inl j) b) = 0 := by
      funext b
      have := congrFun periodPair b
      simpa [Matrix.vecMul, dotProduct, Finset.sum_apply] using this
    have h2 := congrArg (fun w => Matrix.vecMul w (Matrix.of fun j b => inlIdentity P (.inl j) b)⁻¹) hM
    simp only [Matrix.vecMul_vecMul, Matrix.zero_vecMul] at h2
    rwa [Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (matrixNeZero_25 hF hG)), Matrix.vecMul_one] at h2
  refine ⟨c, ?_⟩
  have hgcImpl : g = algebraMap P.L Y.E c := by
    rw [hc, hh, hr0]
    simp
  rw [← hgcImpl, hg]
  abel

theorem inrMembership_6 : MatrixCondition_52 := by
  intro hF hG k K _ _ _ _ 𝓑 ι _ P Y 𝒪
  exact ⟨fun l n i => inrMembership_7 𝒪 l n i, fun l n v hvImpl => infUnfoldIterateMem hF hG 𝒪 l n v hvImpl,
    fun l j => aevalIffMemInl_3 𝒪 l j, fEqAlgebraMap_3 hF hG 𝒪⟩

end Corollaries.Curves
