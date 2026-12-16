import P.NumberFieldHouses.SlopeTwoReduction.LeadMemExpBound

open scoped BigOperators
noncomputable section
namespace Arithmetic.Flat.SlopeTwoReduction.NumberFieldFinrankCondition_27
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial Arithmetic.AllDegreesForm
open ArithmeticProofFramework.ResidueGeometry (PrimeFieldClosure)

variable {p : ℕ} [Fact p.Prime] {ι : Type}

theorem aevalMemDep {ω : ι → ℝ} {c : ℝ} {F : MvPolynomial (Fin 2) (PrimeFieldClosure p)} {δ : ℕ} (hF : F.IsHomogeneous δ)
    {x y : ExpSymSubmoduleValuationSubringData p 2 ι} (hx : x ∈ submoduleDep p _ (PrimeFieldClosure p) ω c) (hy : y ∈ submoduleDep p _ (PrimeFieldClosure p) ω c) :
    aeval ![x, y] F ∈ submoduleDep p _ (PrimeFieldClosure p) ω (δ * c) :=
  submoduleDepBound_5 ω c δ (aevalMemPow hF hx hy)

theorem aevalMemSubmoduleDep_8 {σ : Type} {ω : ι → ℝ} {c : ℝ} (hc : 0 ≤ c) (x : σ → ExpSymSubmoduleValuationSubringData p 2 ι)
    (hx : ∀ i, x i ∈ submoduleDep p _ (PrimeFieldClosure p) ω c) (F : MvPolynomial σ (PrimeFieldClosure p)) :
    aeval x F ∈ submoduleDep p _ (PrimeFieldClosure p) ω (F.totalDegree * c) := by
  have h1 : (1 : ExpSymSubmoduleValuationSubringData p 2 ι) ∈ submoduleDep p _ (PrimeFieldClosure p) ω 0 := by
    rw [depIffSupport]; intro a ha
    rw [← C_1, C_apply] at ha
    rw [Finset.mem_singleton.1 (support_monomial_subset ha)]; simp [asIdealEqP]
  have hprodImpl : ∀ (d : σ →₀ ℕ) (s : Finset σ), ∏ i ∈ s, x i ^ d i ∈ submoduleDep p _ (PrimeFieldClosure p) ω (∑ i ∈ s, (d i : ℝ) * c) := by
    classical
    intro d s
    induction s using Finset.induction_on with
    | empty => simpa using h1
    | insert a s hasImpl ih =>
      rw [Finset.prod_insert hasImpl, Finset.sum_insert hasImpl]
      exact mulMemDep (powMemDep (hx a) _) ih
  have hsum : aeval x F = ∑ d ∈ F.support, aeval x (monomial d (F.coeff d)) := by
    conv_lhs => rw [F.as_sum]
    rw [map_sum]
  rw [hsum]
  refine Submodule.sum_mem _ fun d hd => ?_
  rw [aeval_monomial, ← Algebra.smul_def]
  refine Submodule.smul_mem _ _ (qMemDep_5 ?_ (hprodImpl d d.support))
  rw [← Finset.sum_mul]
  refine mul_le_mul_of_nonneg_right ?_ hc
  have := le_totalDegree hd
  exact_mod_cast (show ∑ i ∈ d.support, d i ≤ F.totalDegree from this)

theorem submoduleDepMembership_32 (g : MvPolynomial ι ℤ) : mvPolynomialSubfield p 2 g ∈ submoduleDep p _ (PrimeFieldClosure p) 1 g.totalDegree := by
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have h := aevalMemSubmoduleDep_8 (p := p) (ω := 1) zero_le_one
    (fun l : ι => (aevalIdentity p (fun _ : ι => 2) (PrimeFieldClosure p) l).coeff 0 ^ p ^ (2 - 1)) (fun l => by
      simp only [aevalIdentity, WittVector.coeff_mk, Nat.ofNat_pos, dite_true, Nat.add_one_sub_one, pow_one]
      exact mvPolynomialMembership_6 _ p (le_of_eq (by simp only [natDegreeBound, Pi.one_apply, one_mul]; field_simp; ring)))
    (map (Int.castRingHom (PrimeFieldClosure p)) g)
  refine qMemDep_5 ?_ h
  rw [mul_one]
  exact_mod_cast Finset.sup_mono (support_map_subset _ _)

variable {r : ℕ} (f : FrameTopSideSideData r)

def MatrixDerivationCondition (x : WittVector p (ExpSymSubmoduleValuationSubringData p 2 (IhCases r))) : Prop :=
  x.coeff 0 ∈ submoduleDep p _ (PrimeFieldClosure p) 1 (1 / p) ⊓ submoduleDep p _ (PrimeFieldClosure p) (fun l => (expBound r l : ℝ)) (1 / p) ∧
    x.coeff 1 ∈ submoduleDep p _ (PrimeFieldClosure p) 1 1 ⊓ submoduleDep p _ (PrimeFieldClosure p) (fun l => (expBound r l : ℝ)) 1

theorem mvPolynomialInProof_78 (l : IhCases r) (hl : expBound r l = 1) : MatrixDerivationCondition (p := p) (symbol p 2 (X l)) := by
  have hX : ∀ {ω : IhCases r → ℝ} {γ : ℝ} (v : elimInr fun _ : IhCases r => 2), ω v.1.1 * natDegreeBound p v ≤ γ →
      (X v : ExpSymSubmoduleValuationSubringData p 2 (IhCases r)) ∈ submoduleDep p _ (PrimeFieldClosure p) ω γ := fun v h => by
    simpa using mvPolynomialMembership_6 (p := p) v 1 (by simpa using h)
  rw [MatrixDerivationCondition, symbolEqElimInr_2, symbolEqElimInr]
  refine ⟨⟨hX _ ?_, hX _ ?_⟩, ⟨hX _ ?_, hX _ ?_⟩⟩ <;> simp only [hl, Pi.one_apply, Nat.cast_one, one_mul] <;>
    first | exact le_of_eq (valueEqZero_133 _ rfl) | exact le_of_eq (idealLeOne_2 _ rfl)

theorem coeffValuation (hs : PrimeDepCondition_10) (hp : p ≠ 2) {x y : WittVector p (ExpSymSubmoduleValuationSubringData p 2 (IhCases r))} (hx : MatrixDerivationCondition x)
    (hy : MatrixDerivationCondition y) : MatrixDerivationCondition (x + y) := by
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hc : ∀ ω : IhCases r → ℝ, x.coeff 0 ∈ submoduleDep p _ (PrimeFieldClosure p) ω (1 / p) → y.coeff 0 ∈ submoduleDep p _ (PrimeFieldClosure p) ω (1 / p) →
      aeval ![x.coeff 0, y.coeff 0] (depInProof_6 p) ∈ submoduleDep p _ (PrimeFieldClosure p) ω 1 := fun ω h₁ h₂ => by
    have := aevalMemDep (hs p hp).1 h₁ h₂
    rwa [mul_one_div_cancel hp0] at this
  refine ⟨?_, ?_⟩
  · rw [WittVector.add_coeff_zero]; exact add_mem hx.1 hy.1
  · rw [coeffIdentity_13 hs hp]
    exact add_mem (add_mem hx.2 hy.2) ⟨hc _ hx.1.1 hy.1.1, hc _ hx.1.2 hy.1.2⟩

theorem symbolInProof_3 (hs : PrimeDepCondition_10) (hp : p ≠ 2) (g : MvPolynomial (IhCases r) ℤ)
    (hg : g = f.computableGt ∨ g = f.snd) : MatrixDerivationCondition (symbol p 2 g) := by
  have ha := mvPolynomialInProof_78 (p := p) (Sum.inl 0 : IhCases r) rfl
  have hb := mvPolynomialInProof_78 (p := p) (Sum.inl 1 : IhCases r) rfl
  have hab : MatrixDerivationCondition (p := p) (symbol p 2 (X (Sum.inl 0) + X (Sum.inl 1) : MvPolynomial (IhCases r) ℤ)) := by
    rw [show symbol p 2 (X (Sum.inl 0) + X (Sum.inl 1) : MvPolynomial (IhCases r) ℤ) =
      symbol p 2 (X (Sum.inl 0)) + symbol p 2 (X (Sum.inl 1)) from eval₂_add _ _]
    exact coeffValuation hs hp ha hb
  rcases hg with rfl | rfl
  · simp only [FrameTopSideSideData.computableGt]
    generalize f.fieldIdentity = i
    fin_cases i
    · exact ha
    · exact hb
    · exact hab
  · simp only [FrameTopSideSideData.snd]
    generalize f.fieldIdentity = i
    fin_cases i
    · exact hb
    · exact ha
    · exact ha

theorem symbolMemSubmoduleDep_2 (hs : PrimeDepCondition_10) (hp : p ≠ 2) {B A : MvPolynomial (Fin 2) (PrimeFieldClosure p)} (hh : EtaleCoordinatesCondition_8 B A) :
    natDegreeLtDerivative B A (symbol p 2 f.computableGt) (symbol p 2 f.snd) ∈ submoduleDep p _ (PrimeFieldClosure p) 1 3 := by
  obtain ⟨δ, hB, hA, -, h2⟩ := hh
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hx := symbolInProof_3 f hs hp _ (Or.inl rfl)
  have hy := symbolInProof_3 f hs hp _ (Or.inr rfl)
  have hpp : (p : ℝ) * (1 / p) = 1 := by field_simp
  have hδ : (δ : ℝ) * (1 / p) ≤ 1 := by
    rw [mul_one_div, div_le_one hp0]; exact_mod_cast (by omega : δ ≤ p)
  have hW : addZeroUnfold (symbol p 2 f.computableGt) (symbol p 2 f.snd) ∈ submoduleDep p _ (PrimeFieldClosure p) 1 2 :=
    sub_mem (qMemDep_5 (by rw [hpp]; norm_num) (mulMemDep (powMemDep hx.1.1 p) hy.2.1))
      (qMemDep_5 (by rw [hpp]; norm_num) (mulMemDep (powMemDep hy.1.1 p) hx.2.1))
  rw [natDegreeLtDerivative]
  refine add_mem (qMemDep_5 ?_ (mulMemDep (aevalMemDep hB hx.1.1 hy.1.1) hW))
    (qMemDep_5 ?_ (mulMemDep (mulMemDep (powMemDep hx.1.1 p) (powMemDep hy.1.1 p)) (aevalMemDep hA hx.1.1 hy.1.1)))
  · linarith
  · rw [hpp]; linarith

theorem leadMemSubmoduleDep (hs : PrimeDepCondition_10) (hp : p ≠ 2) {B A : MvPolynomial (Fin 2) (PrimeFieldClosure p)} (hh : EtaleCoordinatesCondition_8 B A) :
    mvPolynomialSubfield p 2 f.lead * natDegreeLtDerivative B A (symbol p 2 f.computableGt) (symbol p 2 f.snd) ∈ submoduleDep p _ (PrimeFieldClosure p) 1 (symbolInProof r) := by
  have hX : ∀ l : IhCases r, (X l : MvPolynomial (IhCases r) ℤ).totalDegree ≤ 1 := fun l => (totalDegree_X l).le
  have hfst : f.computableGt.totalDegree ≤ 1 := by
    simp only [FrameTopSideSideData.computableGt]; generalize f.fieldIdentity = i
    fin_cases i
    · exact hX _
    · exact hX _
    · exact (totalDegree_add _ _).trans (max_le (hX _) (hX _))
  have hsnd : f.snd.totalDegree ≤ 1 := by
    simp only [FrameTopSideSideData.snd]; generalize f.fieldIdentity = i
    fin_cases i <;> exact hX _
  have hunit : f.mvPolynomialIdentity.totalDegree ≤ 1 := by
    simp only [FrameTopSideSideData.mvPolynomialIdentity]; split_ifs
    · exact hX _
    · simp
  have htop : f.top.totalDegree ≤ 2 := by
    simp only [FrameTopSideSideData.top]; split_ifs
    · refine (totalDegree_sub _ _).trans (max_le ?_ ?_) <;> refine (totalDegree_mul _ _).trans ?_
      · have := hX (Sum.inr (f, 3)); simp only [FrameTopSideSideData.sizeZMod]; omega
      · have := hX (Sum.inr (f, 4)); simp only [FrameTopSideSideData.sizeZMod]; omega
    · omega
  have hlead : f.lead.totalDegree ≤ 3 * f.e := by
    have h2 : (f.sizeZMod 2).totalDegree ≤ 1 := hX _
    refine (totalDegree_mul _ _).trans ?_
    refine (add_le_add ((totalDegree_mul _ _).trans (add_le_add (totalDegree_pow _ _) (totalDegree_pow _ _)))
      (totalDegree_pow _ _)).trans ?_
    have := Nat.mul_le_mul_left 2 hunit
    have := Nat.mul_le_mul_left f.e h2
    have := Nat.mul_le_mul_left (f.e - 1) htop
    have : 1 ≤ f.e := by rcases f with x | x <;> simp [FrameTopSideSideData.e]
    zify [this] at *
    nlinarith
  have he : f.e ≤ r ^ 2 + 1 := by
    rcases f with x | x
    · simp only [FrameTopSideSideData.e, Sum.elim_inl]; have := x.2.2.1.isLt; omega
    · simp [FrameTopSideSideData.e]
  have hstepImpl : 3 * f.e + 3 ≤ symbolInProof r := by
    have h3 : 3 * (r ^ 2 + 1) + 3 ≤ 8 * (r + 1) ^ 3 := by
      ring_nf; nlinarith [Nat.zero_le (r ^ 3), Nat.zero_le r, Nat.zero_le (r ^ 2)]
    simp only [symbolInProof]; omega
  refine qMemDep_5 ?_ (mulMemDep (submoduleDepMembership_32 f.lead) (symbolMemSubmoduleDep_2 f hs hp hh))
  have : (f.lead.totalDegree : ℝ) + 3 ≤ symbolInProof r := by exact_mod_cast (by omega : f.lead.totalDegree + 3 ≤ symbolInProof r)
  exact this

end Arithmetic.Flat.SlopeTwoReduction.NumberFieldFinrankCondition_27

namespace Arithmetic.Flat.SlopeTwoReduction

theorem hnextHdown : ArithmeticFixedDegreeCondition_4 := by
  intro hs p _ r f 𝒲 o G B A hp he hh hg
  exact ⟨NumberFieldFinrankCondition_27.symbolMemSubmoduleDep_2 f hs hp hh, NumberFieldFinrankCondition_27.leadMemSubmoduleDep f hs hp hh,
    HomFalseNeTrueTheory.leadMemExpBound f hs hp he hh hg⟩

end Arithmetic.Flat.SlopeTwoReduction
