import P.NumberFieldAbc.UniformEffectiveAlgebra.ArithmeticVariantsCondition2
import P.NumberFieldAbc.UniformEffectiveAlgebra.SupportCoeff
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import P.NumberFieldAbc.UniformEffectiveAlgebra.ArithmeticCondition

section

noncomputable section
namespace Arithmetic.Variants.Toolkit.UniformEffectiveAlgebra
open Polynomial Arithmetic.V Arithmetic.V.EffectiveForm Arithmetic.V.GrowthSteps Arithmetic.V.MvPolynomialPolynomialRootClsData Arithmetic.V.EffectiveForm.MvPolynomialBoundedDegreeCondition

namespace PolynomialMvPolynomialCondition_3

variable {σ : Type}

theorem boundedDegreeMvPolynomial_2 (g : ℕ) : Bounded g (1 : MvPolynomial σ ℤ) := by
  simpa using boundedDegreeMvPolynomial_4 (σ := σ) (g := g) (m := 1) (by simpa using Nat.one_le_two_pow)

theorem boundedDegree_58 {g : ℕ} {P z : MvPolynomial σ ℤ} (hP : Bounded g P)
    (hz : z = 0 ∨ z = 1) :
    Bounded g (P * z) := by
  rcases hz with rfl | rfl
  · simpa using boundedDegreeMvPolynomial_3 (σ := σ) g
  · simpa using hP

theorem boundedDegreeSylvester {g m n : ℕ} {f h : Polynomial (MvPolynomial σ ℤ)}
    (hf : ∀ k, Bounded g (f.coeff k))
    (hh : ∀ k, Bounded g (h.coeff k)) (i j : Fin (m + n)) : Bounded g (sylvester f h m n i j) := by
  unfold sylvester
  rw [Matrix.of_apply]
  refine Fin.addCases (fun j => ?_) (fun j => ?_) j
  · rw [Fin.addCases_left]
    split_ifs
    · exact hh _
    · exact boundedDegreeMvPolynomial_3 g
  · rw [Fin.addCases_right]
    split_ifs
    · exact hf _
    · exact boundedDegreeMvPolynomial_3 g

theorem boundedDegreeCard_3 {g : ℕ} {τ : Type} [Fintype τ] [DecidableEq τ]
    (M : Matrix τ τ (MvPolynomial σ ℤ))
    (hM : ∀ i j, Bounded g (M i j)) (i j : τ) :
    Bounded (Fintype.card τ * (g + Fintype.card τ)) (M.adjugate i j) := by
  rw [Matrix.adjugate_apply]
  refine boundedDegreeCard _ fun k l => ?_
  rw [Matrix.updateRow_apply]
  split_ifs
  · rw [Pi.single_apply]
    split_ifs
    · exact boundedDegreeMvPolynomial_2 g
    · exact boundedDegreeMvPolynomial_3 g
  · exact hM k l

variable {γ ι K : Type} [Field K]

theorem natDegreeNeZero {c : γ → K} {t : ι → K} {ϑ : K} {W : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)}
    (hW : W.Monic) (hEvalDerivationEqZero : evalDerivation c t ϑ W = 0) : W.natDegree ≠ 0 := by
  intro h
  rw [eq_one_of_monic_natDegree_zero hW h] at hEvalDerivationEqZero
  simp [evalDerivation] at hEvalDerivationEqZero

theorem resultantNeZero {c : γ → K} {t : ι → K} {ϑ : K}
    {W b : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)}
    (hW : W.Monic) (hEvalDerivationEqZero : evalDerivation c t ϑ W = 0) (hminImpl : DegreeEvalDerivationCondition c t ϑ W)
    (hb : evalDerivation c t ϑ b ≠ 0) :
    derivationInProof_2 c t (resultant W b W.natDegree b.natDegree) ≠ 0 := by
  set N := W.natDegree
  set n := b.natDegree
  set φ := derivationInProof_2 c t
  set φ' := φ.rangeRestrict
  set s := φ.range.subtype
  have hCardEqMulLeMulLeft : s.comp φ' = φ := RingHom.ext fun _ => rfl
  intro h0
  have hres : resultant (W.map φ') (b.map φ') N n = 0 := by
    rw [resultant_map_map]
    exact Subtype.ext h0
  obtain ⟨v, hv0Impl, hvImpl⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hres
  have hf : (W.map φ').natDegree ≤ N := natDegree_map_le
  have hg : (b.map φ').natDegree ≤ n := natDegree_map_le
  set B₁ := ((degreeLT.basis φ.range N).prod (degreeLT.basis φ.range n)).reindex finSumFinEquiv
  set B₂ := degreeLT.basis φ.range (N + n)
  set L := sylvesterMap (W.map φ') (b.map φ') hf hg
  set Y := B₁.equivFun.symm v
  have hY : L Y = 0 := by
    apply B₂.repr.injective
    rw [map_zero]
    ext i
    have := congrFun (LinearMap.toMatrix_mulVec_repr B₁ B₂ L Y) i
    rw [toMatrix_sylvesterMap'] at this
    rw [← this]
    have hv' : (B₁.repr Y : Fin (N + n) → φ.range) = v := by
      rw [← Module.Basis.equivFun_apply]
      exact B₁.equivFun.apply_symm_apply v
    rw [hv', hvImpl]
    rfl
  have aevalEqEvalEval : W.map φ' * (Y.2 : Polynomial φ.range) + b.map φ' *
      (Y.1 : Polynomial φ.range) = 0 := by
    simpa [L] using congrArg Subtype.val hY
  have logHeightLeFinrank := congrArg (fun p => (p.map s).eval ϑ) aevalEqEvalEval
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_map, hCardEqMulLeMulLeft, eval_add, eval_mul,
      eval_map,
    Polynomial.map_zero, eval_zero] at logHeightLeFinrank
  have hEvalIdentity_28 : W.eval₂ φ ϑ = 0 := hEvalDerivationEqZero
  have hb' : b.eval₂ φ ϑ ≠ 0 := hb
  rw [hEvalIdentity_28, zero_mul, zero_add] at logHeightLeFinrank
  have hr : ((Y.1 : Polynomial φ.range).map s).eval ϑ = 0 := by
    rw [eval_map]
    exact (mul_eq_zero.1 logHeightLeFinrank).resolve_left hb'
  obtain ⟨a, ha, hasImpl⟩ := exists_support_eq_of_mem_lifts
    (lifts_iff_coeff_lifts _ |>.2 fun k => φ.rangeRestrict_surjective _ :
        (Y.1 : Polynomial φ.range) ∈ lifts φ')
  have hdegImpl : a.degree < W.degree := by
    have h1 : (Y.1 : Polynomial φ.range).degree < N := mem_degreeLT.1 Y.1.2
    rw [degree_eq_natDegree hW.ne_zero]
    unfold degree
    rw [hasImpl]
    exact h1
  have hSingleIdentityDivisibility : evalDerivation c t ϑ a = 0 := by
    change a.eval₂ φ ϑ = 0
    rw [← eval_map, ← hCardEqMulLeMulLeft, ← Polynomial.map_map, ha]
    exact hr
  have hHahnSeriesIdentity : (Y.1 : Polynomial φ.range) = 0 := by
    ext k
    rw [← ha, coeff_map, coeff_zero]
    exact (hminImpl a hdegImpl hSingleIdentityDivisibility k).trans (ZeroMemClass.coe_zero _).symm
  have hOneIdentity_12 : (Y.2 : Polynomial φ.range) = 0 := by
    rw [hHahnSeriesIdentity, mul_zero, add_zero] at aevalEqEvalEval
    exact ((hW.map φ').mul_right_eq_zero_iff).1 aevalEqEvalEval
  apply hv0Impl
  have hY0Impl : Y = 0 := Prod.ext (Subtype.ext hHahnSeriesIdentity) (Subtype.ext hOneIdentity_12)
  have : B₁.equivFun Y = v := B₁.equivFun.apply_symm_apply v
  rw [← this, hY0Impl, map_zero]

theorem natDegreeEqResultant {g : ℕ} {W b : Polynomial (MvPolynomial σ ℤ)} (hN : W.natDegree ≠ 0)
    (hW : ∀ k, Bounded g (W.coeff k)) (hb : ∀ k, Bounded g (b.coeff k)) :
    ∃ p r : Polynomial (MvPolynomial σ ℤ), r.natDegree ≤ W.natDegree ∧
      (∀ k, Bounded ((W.natDegree + b.natDegree) * (g + (W.natDegree + b.natDegree)) +
        (W.natDegree + b.natDegree) + (W.natDegree + b.natDegree)) (r.coeff k)) ∧
      W * p + b * r = C (resultant W b W.natDegree b.natDegree) := by
  set N := W.natDegree
  set n := b.natDegree
  have H : N ≠ 0 ∨ n ≠ 0 := Or.inl hN
  set v : (MvPolynomial σ ℤ)[X]_(N + n) := ⟨1, by simpa [Polynomial.mem_degreeLT,
    ← Nat.cast_add, Nat.pos_iff_ne_zero, not_and_or, -not_and] using H⟩
  set Y := adjSylvester (m := N) (n := n) W b v
  have key : (sylvesterMap W b le_rfl le_rfl Y).1 = _ :=
    congr(($(sylveserMap_comp_adjSylvester W b (m := N) (n := n) le_rfl le_rfl) v).1)
  refine ⟨Y.2, Y.1, natDegree_le_of_degree_le (mem_degreeLT.1 Y.1.2).le, fun k => ?_,
    by simpa [Algebra.smul_def, v] using key⟩
  set A := (sylvester W b N n).adjugate
  set B₁ := ((degreeLT.basis (MvPolynomial σ ℤ) N).prod
      (degreeLT.basis (MvPolynomial σ ℤ) n)).reindex
    finSumFinEquiv
  set B₂ := degreeLT.basis (MvPolynomial σ ℤ) (N + n)
  have hA : ∀ i j, Bounded ((N + n) * (g + (N + n))) (A i j) := fun i j => by
    simpa using boundedDegreeCard_3 _ (boundedDegreeSylvester (m := N) (n := n) hW hb) i j
  have h01Impl : ∀ i, B₂.repr v i = 0 ∨ B₂.repr v i = 1 := fun i => by
    rw [degreeLT.basis_repr, coeff_one]
    split_ifs
    · exact Or.inr rfl
    · exact Or.inl rfl
  have hx : ∀ j, Bounded ((N + n) * (g + (N + n)) + (N + n)) (Matrix.mulVec A (B₂.repr v) j) :=
      fun j => by
    simpa [Matrix.mulVec, dotProduct] using
      boundedDegreeMembership_2 Finset.univ _ fun i _ => boundedDegree_58 (hA j i) (h01Impl i)
  have hz : ∀ j, ((B₁ j).1 : Polynomial (MvPolynomial σ ℤ)).coeff k = 0 ∨
      ((B₁ j).1 : Polynomial (MvPolynomial σ ℤ)).coeff k = 1 := fun j => by
    refine Fin.addCases (fun i => ?_) (fun i => ?_) j
    · rw [show B₁ (Fin.castAdd n i) = _ from degreeLT.basisProd_castAdd
          (R := MvPolynomial σ ℤ) N n i,
        degreeLT.basis_val, coeff_X_pow]
      split_ifs
      · exact Or.inr rfl
      · exact Or.inl rfl
    · rw [show B₁ (Fin.natAdd N i) = _ from degreeLT.basisProd_natAdd (R := MvPolynomial σ ℤ) N n i]
      exact Or.inl (by simp)
  have hY : (Y.1 : Polynomial (MvPolynomial σ ℤ)).coeff k =
      ∑ j, Matrix.mulVec A (B₂.repr v) j * ((B₁ j).1 : Polynomial (MvPolynomial σ ℤ)).coeff k := by
    simp only [Y, adjSylvester, Matrix.toLin_apply, Prod.fst_sum, Prod.smul_fst, Submodule.coe_sum,
      Submodule.coe_smul, finsetSum_coeff, coeff_smul, smul_eq_mul]
    rfl
  rw [hY]
  simpa using boundedDegreeMembership_2 Finset.univ _ fun j _ => boundedDegree_58 (hx j) (hz j)

theorem cardLeAnalyticAt {a : ℕ} {G G' : ℕ → ℕ} (h : MatrixTranslateIsSymmPhaseCases a G G') (g : ℕ) : (g + 2) ^ 3 ≤ G' g := by
  have hcastInProof : (g + 2) ^ 3 ≤ arithmeticInProof a g := by
    unfold arithmeticInProof
    calc (g + 2) ^ 3 ≤ (a + g + 2) ^ 3 := Nat.pow_le_pow_left (by omega) 3
      _ ≤ (a + g + 2) ^ (a + 10) ^ 2 :=
        Nat.pow_le_pow_right (by omega) (le_trans (by norm_num)
            (Nat.pow_le_pow_left (Nat.le_add_left 10 a) 2))
  have hG : ∀ x, x ≤ G x := fun x => by
    refine le_trans ?_ (h.1.2 x)
    unfold arithmeticInProof
    calc x ≤ a + x + 2 := by omega
      _ ≤ (a + x + 2) ^ (a + 10) ^ 2 := Nat.le_self_pow (by positivity) _
  have hitImpl : ∀ k, g ≤ G^[k] g := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [Function.iterate_succ_apply']; exact ih.trans (hG _)
  have h9Impl : G g ≤ G^[9] g := by
    rw [show 9 = 8 + 1 from rfl, Function.iterate_succ_apply']
    exact h.1.1 (hitImpl 8)
  exact hcastInProof.trans ((h.1.2 g).trans (h9Impl.trans (h.2 g)))

end PolynomialMvPolynomialCondition_3

open PolynomialMvPolynomialCondition_3 in
theorem hstepNatDegree : ArithmeticVariantsCondition_14 := by
  intro a G G' hstepImpl g K γ ι _ c t ϑ W b hW hTotalDegreeLeG hbg hEvalDerivationEqZero hminImpl hb
  have hN := natDegreeNeZero hW hEvalDerivationEqZero
  obtain ⟨p, r, hr, hrc, hidImpl⟩ := natDegreeEqResultant hN hTotalDegreeLeG.2 hbg.2
  have hs : W.natDegree + b.natDegree ≤ 2 * g := by
    have := hTotalDegreeLeG.1
    have := hbg.1
    omega
  have toIntegerInProof := cardLeAnalyticAt hstepImpl g
  set s := W.natDegree + b.natDegree
  have hsize : s * (g + s) + s + s ≤ G' g := by
    refine le_trans ?_ toIntegerInProof
    have h1 := Nat.mul_le_mul hs (Nat.add_le_add_left hs g)
    have h2 : 2 * g * (g + 2 * g) + 2 * g + 2 * g ≤ (g + 2) ^ 3 := by ring_nf; nlinarith
    omega
  refine ⟨resultant W b W.natDegree b.natDegree, r, ?_, ⟨?_, fun k => boundedDegree hsize (hrc k)⟩,
    resultantNeZero hW hEvalDerivationEqZero hminImpl hb, ?_⟩
  · refine boundedDegree (le_trans (by omega : s * (g + s) ≤ s * (g + s) + s + s) hsize) ?_
    unfold resultant
    simpa [s] using boundedDegreeCard _ (boundedDegreeSylvester (m := W.natDegree)
        (n := b.natDegree) hTotalDegreeLeG.2 hbg.2)
  · have := hTotalDegreeLeG.1
    have : g ≤ (g + 2) ^ 3 := le_trans (by omega) (Nat.le_self_pow (by norm_num) _)
    omega
  · have h := congrArg (eval₂ (derivationInProof_2 c t) ϑ) hidImpl
    simp only [eval₂_add, eval₂_mul, eval₂_C] at h
    unfold evalDerivation at hEvalDerivationEqZero ⊢
    rw [hEvalDerivationEqZero, zero_mul, zero_add] at h
    rw [← h, mul_comm]

end Arithmetic.Variants.Toolkit.UniformEffectiveAlgebra

end

end

section

noncomputable section
namespace Arithmetic.Variants.Toolkit.UniformEffectiveAlgebra
open MvPolynomial Arithmetic.V.EffectiveForm Arithmetic.V.GrowthSteps
open Arithmetic.V.EffectiveLogDerivatives.TopologicalSpaceENNRealCondition (subst)
open Fintype (card)

def baseChangeToAffine {ι K : Type} [CommRing K] [Fintype ι] {s : ℕ} (x : ι → K) (t : Fin s → K) :
    ι ⊕ Option (Fin s) → MvPolynomial ι K :=
  Sum.elim X fun o => o.elim (∑ l, C (x l) * X l) fun i => C (t i)

def elimInProof_17 {ι K : Type} [CommRing K] [Fintype ι] {s : ℕ} (μ : ι → ℕ) (x : ι → K)
    (t : Fin s → K) :
    ι ⊕ Option (Fin s) → K :=
  Sum.elim (fun l => (μ l : K)) fun o => o.elim (∑ l, (μ l : K) * x l) t

variable (a : ℕ) (G : ℕ → ℕ)

def CharZeroMvPolynomialCondition_21 : Prop := ∀ (g s : ℕ) (F K γ ι : Type) [Field F] [CharZero F] [Field K]
    [Algebra F K] [Fintype γ]
  [Fintype ι] (c : γ → F) (e : Fin s ↪ ι) (ρ : ι → MvPolynomial (γ ⊕ ι) ℤ) (x : ι → K), card ι ≤ a →
  (∀ i, Bounded g (ρ i)) → AevalPderivCondition (Finset.univ.map e) (fun i => subst c (ρ i)) x →
    ∃ P : MvPolynomial (γ ⊕ (ι ⊕ Option (Fin s))) ℤ, Bounded (G g) P ∧ subst c P ≠ 0 ∧
      aeval (baseChangeToAffine x (x ∘ e)) (subst c P) = 0

def CharZeroMvPolynomialCondition_10 : Prop := ∀ (s : ℕ) (F K ι : Type) [Field F] [CharZero F] [Field K]
    [Algebra F K] [Fintype ι]
  (W : MvPolynomial (ι ⊕ Option (Fin s)) F) (x : ι → K) (t : Fin s → K), W ≠ 0 →
      AlgebraicIndependent F t →
  aeval (baseChangeToAffine x t) W = 0 → ∃ (V : MvPolynomial (ι ⊕ Option (Fin s)) F) (μ : ι → ℕ), V ∣ W ∧
    (∃ α, V.coeff α = 1) ∧ (∀ l, μ l ≤ W.totalDegree) ∧ aeval (elimInProof_17 μ x t) V = 0 ∧
    aeval (elimInProof_17 μ x t) (pderiv (.inr none) V) ≠ 0 ∧
    ∀ l, x l * aeval (elimInProof_17 μ x t) (pderiv (.inr none) V) =
        -aeval (elimInProof_17 μ x t) (pderiv (.inl l) V)

def NumberFieldPolynomialCondition_3 : Prop := ∀ (s : ℕ) (F K : Type) [Field F] [Field K] [Algebra F K]
  (W : MvPolynomial (Option (Fin s)) F) (ϑ : K) (t : Fin s → K), W ≠ 0 → AlgebraicIndependent F t →
  aeval (fun o : Option (Fin s) => o.elim ϑ t) W = 0 → ∃ V :
      MvPolynomial (Option (Fin s)) F, V ∣ W ∧
    (∃ α, V.coeff α = 1) ∧ aeval (fun o : Option (Fin s) => o.elim ϑ t) V = 0 ∧
        0 < V.degreeOf none ∧
    ∀ b : Polynomial (MvPolynomial (Fin s) F), b.natDegree < V.degreeOf none →
      b.eval₂ (aeval t).toRingHom ϑ = 0 → b = 0

def MonotoneConditionCondition_3 : Prop := ∀ a G, MonotoneCondition a G → CharZeroMvPolynomialCondition_4 a G → CharZeroMvPolynomialCondition_21 a G^[2]

end Arithmetic.Variants.Toolkit.UniformEffectiveAlgebra

end

end

section

noncomputable section
namespace Arithmetic.Variants.Toolkit.UniformEffectiveAlgebra
open MvPolynomial Arithmetic.V.EffectiveForm Arithmetic.V.GrowthSteps Arithmetic.V.EffectiveForm.MvPolynomialBoundedDegreeCondition
open Arithmetic.V.EffectiveLogDerivatives.TopologicalSpaceENNRealCondition (subst)
open Fintype (card)

namespace CharZeroMvPolynomialCondition_21

theorem wEqZero_3 {ι K L : Type} [Fintype ι] [Field K] [Field L] (ψ : K →+* L) (T : Finset ι)
    (A : ι → ι → K) (hA : ∀ v : ι → K, (∀ l ∈ T, v l = 0) → (∀ i ∉ T, ∑ l, v l * A i l = 0) → v = 0)
    (w : ι → L) (hT : ∀ l ∈ T, w l = 0) (hw : ∀ i ∉ T, ∑ l, w l * ψ (A i l) = 0) : w = 0 := by
  classical
  have hsum : ∀ {R : Type} [CommRing R] (u c : ι → R), (∀ l ∈ T, u l = 0) →
      ∑ l, u l * c l = ∑ l : {l // l ∉ T}, u l * c l := by
    intro R _ u c hu
    rw [← Fintype.sum_subtype_add_sum_subtype (fun l => l ∈ T)]
    rw [Finset.sum_eq_zero (fun l _ => by rw [hu l l.2, zero_mul]), zero_add]
  let B : Matrix {l // l ∉ T} {l // l ∉ T} K := fun i l => A i l
  have hB : B.det ≠ 0 := by
    intro h0
    obtain ⟨u, hu0, hu⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
    apply hu0
    let v : ι → K := fun l => if h : l ∈ T then 0 else u ⟨l, h⟩
    have hvT : ∀ l ∈ T, v l = 0 := fun l hl => by simp [v, hl]
    have hvImpl := hA v hvT fun i hi => by
      rw [hsum v _ hvT]
      have := congrFun hu ⟨i, hi⟩
      simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at this
      rw [← this]
      refine Finset.sum_congr rfl fun l _ => ?_
      simp [v, l.2, B, mul_comm]
    funext l
    have := congrFun hvImpl l
    simpa [v, l.2] using this
  have hB' : (B.map ψ).det ≠ 0 := by
    rw [show B.map ψ = ψ.mapMatrix B from rfl, ← RingHom.map_det]
    exact (map_ne_zero ψ).2 hB
  have hu : (fun l : {l // l ∉ T} => w l) = 0 := by
    by_contra hNeInProof
    refine hB' (Matrix.exists_mulVec_eq_zero_iff.1 ⟨_, hNeInProof, ?_⟩)
    funext i
    have := hw i i.2
    rw [hsum w _ hT] at this
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.zero_apply]
    rw [← this]
    exact Finset.sum_congr rfl fun l _ => mul_comm _ _
  funext l
  by_cases hl : l ∈ T
  · exact hT l hl
  · exact congrFun hu ⟨l, hl⟩

theorem renameIdentity_6 {π σ τ F : Type} [CommRing F] (p : π → F) (f : σ → τ)
    (P : MvPolynomial (π ⊕ σ) ℤ) :
    subst p (rename (Sum.map id f) P) = rename f (subst p P) := by
  induction P using MvPolynomial.induction_on with
  | C r => simp [subst]
  | add P Q hP hQ => simp_all [subst]
  | mul_X P i hP => cases i <;> simp_all [subst]

end CharZeroMvPolynomialCondition_21

open CharZeroMvPolynomialCondition_21 in
theorem fractionRingMvPolynomial_2 : MonotoneConditionCondition_3 := by
  intro a G hG hE g s F K γ ι _ _ _ _ _ _ c e ρ x hι hρ hx
  classical
  let L := FractionRing (MvPolynomial ι K)
  let Φ : MvPolynomial ι K →ₐ[F] L := IsScalarTower.toAlgHom F (MvPolynomial ι K) L
  have hΦ : Function.Injective Φ := IsFractionRing.injective (MvPolynomial ι K) L
  let ψ : K →ₐ[F] L := Φ.comp (IsScalarTower.toAlgHom F K (MvPolynomial ι K))
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap F L).injective
  let E : ι ⊕ Fin s ↪ ι ⊕ ι := Function.Embedding.sumMap (Function.Embedding.refl ι) e
  let T : Finset (ι ⊕ ι) := Finset.univ.map E
  let ρ' : ι ⊕ ι → MvPolynomial (γ ⊕ (ι ⊕ ι)) ℤ :=
      Sum.elim 0 fun i => rename (Sum.map id Sum.inr) (ρ i)
  let h : MvPolynomial (γ ⊕ (ι ⊕ ι)) ℤ := ∑ l, X (Sum.inr (Sum.inl l)) * X (Sum.inr (Sum.inr l))
  let x' : ι ⊕ ι → L := fun y => Φ (Sum.elim X (fun l => C (x l)) y)
  have hcastInProof : a + g + 2 ≤ G g := by
    refine le_trans ?_ (hG.2 g)
    unfold arithmeticInProof
    calc a + g + 2 = (a + g + 2) ^ 1 := (pow_one _).symm
      _ ≤ _ := Nat.pow_le_pow_right (by omega) (Nat.one_le_pow _ _ (by omega))
  have hLamBound_4 : ∀ i, Bounded (G g) (ρ' i) := by
    rintro (i | i)
    · exact boundedDegreeMvPolynomial_3 _
    · exact boundedDegree (by omega) (boundedDegreeRename (hρ i) _)
  have hh : Bounded (G g) h := by
    refine boundedDegree ?_ (boundedDegreeMembership_2 Finset.univ _ fun l _ =>
        boundedDegree_3 (boundedDegreeMvPolynomial _) (boundedDegreeMvPolynomial _))
    rw [Finset.card_univ]
    omega
  have hinl : ∀ l, Sum.inl l ∈ T := fun l => Finset.mem_map_of_mem E (Finset.mem_univ (Sum.inl l))
  have hinr : ∀ i, Sum.inr i ∈ T ↔ i ∈ Finset.univ.map e := by
    intro i
    constructor
    · intro hi
      obtain ⟨y, -, hy⟩ := Finset.mem_map.1 hi
      rcases y with l | j
      · exact absurd hy (by simp [E])
      · have hj : e j = i := Sum.inr_injective hy
        exact hj ▸ Finset.mem_map_of_mem e (Finset.mem_univ j)
    · intro hi
      obtain ⟨j, -, rfl⟩ := Finset.mem_map.1 hi
      exact Finset.mem_map_of_mem E (Finset.mem_univ (Sum.inr j))
  have hxr : ∀ q : MvPolynomial ι F, aeval (fun l => x' (Sum.inr l)) q = ψ (aeval x q) := by
    intro q
    rw [comp_aeval_apply]
    rfl
  have hx' : AevalPderivCondition T (fun i => subst c (ρ' i)) x' := by
    constructor
    · rintro (l | i) hi
      · exact absurd (hinl l) hi
      · simp only [ρ', Sum.elim_inr]
        rw [renameIdentity_6, aeval_rename]
        change aeval (fun l => x' (Sum.inr l)) _ = 0
        rw [hxr, hx.1 i (fun hm => hi ((hinr i).2 hm)), map_zero]
    · intro v hvT hvImpl
      have hw := wEqZero_3 ψ.toRingHom (Finset.univ.map e)
        (fun i l => aeval x (pderiv l (subst c (ρ i)))) hx.2 (fun l => v (Sum.inr l))
        (fun l hl => hvT _ ((hinr l).2 hl)) fun i hi => by
          have := hvImpl (Sum.inr i) fun hm => hi ((hinr i).1 hm)
          rw [Fintype.sum_sum_type, Finset.sum_eq_zero
              (fun l _ => by rw [hvT _ (hinl l), zero_mul]),
            zero_add] at this
          rw [← this]
          refine Finset.sum_congr rfl fun l _ => ?_
          simp only [ρ', Sum.elim_inr]
          rw [renameIdentity_6, pderiv_rename Sum.inr_injective, aeval_rename]
          change _ = _ * aeval (fun l => x' (Sum.inr l)) _
          rw [hxr]
          rfl
      funext y
      rcases y with l | l
      · exact hvT _ (hinl l)
      · exact congrFun hw l
  obtain ⟨P₀, hP₀, hNeInProof, hvalImpl⟩ := hE (G g) F L γ (ι ⊕ ι) c T ρ' h x' (by simp; omega) hLamBound_4 hh hx'
  let σ : T → ι ⊕ Fin s := fun t => (Finset.mem_map.1 t.2).choose
  have hσ : ∀ t : T, E (σ t) = t := fun t => (Finset.mem_map.1 t.2).choose_spec.2
  let φ : Option T → ι ⊕ Option (Fin s) :=
      fun o => o.elim (Sum.inr none) fun t => Sum.map id some (σ t)
  have hφ : Function.Injective φ := by
    rintro (_ | t) (_ | t') hφ
    · rfl
    · rcases onePoint_32 : σ t' with l | j <;> simp [φ, onePoint_32] at hφ
    · rcases onePoint_32 : σ t with l | j <;> simp [φ, onePoint_32] at hφ
    · have : σ t = σ t' := (Sum.map_injective.2 ⟨Function.injective_id, Option.some_injective _⟩) hφ
      have := congrArg E this
      rw [hσ, hσ] at this
      exact congrArg some (Subtype.ext this)
  refine ⟨rename (Sum.map id φ) P₀, boundedDegreeRename hP₀ _, ?_, ?_⟩
  · rw [renameIdentity_6]
    exact fun h0 => hNeInProof (rename_injective φ hφ (by rw [h0, map_zero]))
  · rw [renameIdentity_6, aeval_rename]
    apply hΦ
    rw [map_zero, comp_aeval_apply, ← hvalImpl]
    refine congrArg (fun f => aeval f (subst c P₀)) (funext fun o => ?_)
    rcases o with _ | t
    · simp [φ, baseChangeToAffine, subst, h, x', mul_comm]
    · obtain ⟨y, hy⟩ : ∃ y, σ t = y := ⟨_, rfl⟩
      have ht : (t : ι ⊕ ι) = E y := by rw [← hy, hσ]
      simp only [Function.comp_apply, φ, hy, Option.elim]
      rw [ht]
      rcases y with l | j <;> simp [E, baseChangeToAffine, x']

end Arithmetic.Variants.Toolkit.UniformEffectiveAlgebra

end

end
