module
public import P.FaltingsHeightBounds.ThetaUniformization.ArithmeticAbelianHeightsCondition2

public section

noncomputable section

namespace Arithmetic.AbelianHeights

open CategoryTheory AlgebraicGeometry Opposite

namespace AbelianVariety

variable {F : Type} [Field F]

private def polynomialMvPolynomial_11 {R : Type} [CommRing R] {Y : Scheme} (P : Spec (.of R) ⟶ Y) (U : Y.Opens)
    (hP : ⊤ ≤ P ⁻¹ᵁ U) : Γ(Y, U) →+* R :=
  (P.appLE U ⊤ hP ≫ (Scheme.ΓSpecIso (.of R)).hom).hom

private lemma sectionValueIdentity_7 {R : Type} [CommRing R] {Y : Scheme}
    (P : Spec (.of R) ⟶ Y) (U : Y.Opens) (hP : ⊤ ≤ P ⁻¹ᵁ U) (s : Γ(Y, U)) :
    sectionValue P U s = polynomialMvPolynomial_11 P U hP s := by
  simp only [sectionValue, hP, ↓reduceDIte]
  rfl

private lemma sectionValueIdentity {R : Type} [CommRing R] {Y : Scheme} (P : Spec (.of R) ⟶ Y)
    {U W : Y.Opens} (hWU : W ≤ U) (hW : ⊤ ≤ P ⁻¹ᵁ W) (s : Γ(Y, U)) :
    sectionValue P W (Y.presheaf.map (homOfLE hWU).op s) = sectionValue P U s := by
  rw [sectionValueIdentity_7 P W hW, sectionValueIdentity_7 P U (hW.trans
    ((TopologicalSpace.Opens.map P.base).map (homOfLE hWU)).le)]
  have hc : Y.presheaf.map (homOfLE hWU).op ≫ P.appLE W ⊤ hW = P.appLE U ⊤
      (hW.trans ((TopologicalSpace.Opens.map P.base).map (homOfLE hWU)).le) :=
    Scheme.Hom.map_appLE _ _ _
  simp only [polynomialMvPolynomial_11, ← hc]
  rfl

private def toOverInProof_2 (A : AbelianVariety F) (W : A.toOver.left.Opens) (a : F) :
    Γ(A.toOver.left, W) :=
  A.toOver.left.presheaf.map (homOfLE le_top).op
    (A.toOver.hom.appTop ((Scheme.ΓSpecIso (.of F)).inv a))

private lemma toOverEqAlgebraMap (A : AbelianVariety F) (W : A.toOver.left.Opens) [Nonempty W]
    (a : F) : A.toOver.left.germToFunctionField W (toOverInProof_2 A W a) =
      algebraMap F A.functionField a := by
  rw [toOverInProof_2, RingHom.algebraMap_toAlgebra]
  simp only [CommRingCat.hom_comp, RingHom.comp_apply]
  exact TopCat.Presheaf.germ_res_apply _ _ _ _ _

private lemma sectionValueIdentity_18 (A : AbelianVariety F) {σ : F →+* ℂ}
    (P : specOver σ ⟶ A.toOver) (W : A.toOver.left.Opens) (hW : ⊤ ≤ P.left ⁻¹ᵁ W)
    (a : F) : sectionValue P.left W (toOverInProof_2 A W a) = σ a := by
  rw [toOverInProof_2, sectionValueIdentity _ _ hW, sectionValueIdentity_7 _ ⊤ le_top]
  have hw := Over.w P
  simp only [polynomialMvPolynomial_11, CommRingCat.hom_comp, RingHom.comp_apply]
  have key : ∀ e, P.left.appLE ⊤ ⊤ e = P.left.appTop :=
    fun _ => Scheme.Hom.appLE_eq_app _
  have hc : A.toOver.hom.appTop ≫ P.left.appTop =
      (Spec.map (CommRingCat.ofHom σ)).appTop := by
    rw [← Scheme.Hom.comp_appTop, hw]
    rfl
  erw [key]
  rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply, ← Category.assoc, hc,
    Scheme.ΓSpecIso_naturality]
  simp

private lemma topLeInf {X Y : Scheme} (g : X ⟶ Y) {ι : Type} (s : Finset ι)
    (U : ι → Y.Opens) (h : ∀ i ∈ s, ⊤ ≤ g ⁻¹ᵁ U i) : ⊤ ≤ g ⁻¹ᵁ s.inf U := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s _ ih =>
    rw [Finset.inf_insert]
    exact le_inf (h i (Finset.mem_insert_self i s))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

private lemma toOverIdentity (A : AbelianVariety F) {U W : A.toOver.left.Opens} [Nonempty U]
    [Nonempty W] (hWU : W ≤ U) (s : Γ(A.toOver.left, U)) :
    A.toOver.left.germToFunctionField W (A.toOver.left.presheaf.map (homOfLE hWU).op s) =
      A.toOver.left.germToFunctionField U s :=
  TopCat.Presheaf.germ_res_apply _ _ _ _ _

private lemma sectionValueIdentity_17 (A : AbelianVariety F) {σ : F →+* ℂ} {m : ℕ}
    (Q : specOver σ ⟶ A.toOver) {f : A.functionField} {e : Fin m → A.functionField}
    (a : Fin m → F) (hf : f = ∑ k, algebraMap F A.functionField (a k) * e k)
    {U : A.toOver.left.Opens} [Nonempty U] {s : Γ(A.toOver.left, U)}
    (hs : A.toOver.left.germToFunctionField U s = f) (hQ : ⊤ ≤ Q.left ⁻¹ᵁ U)
    {SubmoduleMemPtsCondition : Fin m → A.toOver.left.Opens} [∀ k, Nonempty (SubmoduleMemPtsCondition k)] {ssImpl : ∀ k, Γ(A.toOver.left, SubmoduleMemPtsCondition k)}
    (hss : ∀ k, A.toOver.left.germToFunctionField (SubmoduleMemPtsCondition k) (ssImpl k) = e k)
    (realInProof_53 : ∀ k, ⊤ ≤ Q.left ⁻¹ᵁ SubmoduleMemPtsCondition k) :
    sectionValue Q.left U s = ∑ k, σ (a k) * sectionValue Q.left (SubmoduleMemPtsCondition k) (ssImpl k) := by
  let W : A.toOver.left.Opens := U ⊓ Finset.univ.inf SubmoduleMemPtsCondition
  have hWU : W ≤ U := inf_le_left
  have hSubmoduleEqValuationSubring : ∀ k, W ≤ SubmoduleMemPtsCondition k := fun k => inf_le_right.trans (Finset.inf_le (Finset.mem_univ k))
  have hQW : ⊤ ≤ Q.left ⁻¹ᵁ W :=
    le_inf hQ (topLeInf _ _ _ fun k _ => realInProof_53 k)
  obtain ⟨x₀⟩ : Nonempty (Spec (.of ℂ)) := inferInstance
  have : Nonempty W := ⟨⟨Q.left.base x₀, hQW (by simp)⟩⟩
  have hd : A.toOver.left.presheaf.map (homOfLE hWU).op s -
      ∑ k, toOverInProof_2 A W (a k) * A.toOver.left.presheaf.map (homOfLE (hSubmoduleEqValuationSubring k)).op (ssImpl k) = 0 := by
    apply A.toOver.left.germToFunctionField_injective W
    rw [map_sub, map_sum, map_zero, toOverIdentity, hs, hf, sub_eq_zero]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_mul, toOverEqAlgebraMap, toOverIdentity, hss]
  have hvImpl := congrArg (polynomialMvPolynomial_11 Q.left W hQW) hd
  rw [map_sub, map_sum, map_zero, sub_eq_zero] at hvImpl
  rw [← sectionValueIdentity Q.left hWU hQW, sectionValueIdentity_7 Q.left W hQW, hvImpl]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_mul, ← sectionValueIdentity_7 _ _ hQW, ← sectionValueIdentity_7 _ _ hQW,
    sectionValueIdentity _ _ hQW, sectionValueIdentity_18 _ _ _ hQW]

private lemma algebraMapGtSum (A : AbelianVariety F) {σ : F →+* ℂ} {n m : ℕ}
    (ψ : (Fin n → ℂ) → A.points σ) {V : Set (Fin n → ℂ)} {f : A.functionField}
    {h : (Fin n → ℂ) → ℂ} {e : Fin m → A.functionField} {he : Fin m → (Fin n → ℂ) → ℂ}
    (a : Fin m → F) (hf : f = ∑ k, algebraMap F A.functionField (a k) * e k)
    (rangeInProof_4 : A.ToOverOpensCondition ψ f h V) (expSym_6 : ∀ k, A.ToOverOpensCondition ψ (e k) (he k) V) :
    ∀ z ∈ V, h z = ∑ k, σ (a k) * he k z := by
  intro z hz
  obtain ⟨U, hU, s, hs, hsvImpl⟩ := rangeInProof_4
  choose SubmoduleMemPtsCondition hUs ssImpl hss expSym_51 using expSym_6
  rw [(hsvImpl z hz).2]
  simp only [fun k => (expSym_51 k z hz).2]
  exact sectionValueIdentity_17 A (Additive.toMul (ψ z)) a hf hs (hsvImpl z hz).1 hss
    fun k => (expSym_51 k z hz).1

end AbelianVariety

open AbelianVariety

private lemma functionFieldDim (hI : AbelianVarietyToOverCondition_3) (F : Type)
    [Field F] (A : AbelianVariety F) (σ : F →+* ℂ) (U : A.toOver.left.Opens)
    (t : Fin A.dim → Γ(A.toOver.left, U)) (u : (Fin A.dim → ℂ) →+ A.points σ)
    (N : Matrix (Fin A.dim) (Fin A.dim) ℂ) (M : ℕ) (hM : 0 < M) (hu : AbelianVarietyToOverOpensToOverData t u)
    (hN : N.det ≠ 0) :
    ∀ (n : ℕ) (c : Fin n → ℂ) (f : Fin n → A.functionField) (h : Fin n → (Fin A.dim → ℂ) → ℂ)
      (V : Set (Fin A.dim → ℂ)), IsOpen V → V.Nonempty →
      (letI := σ.toAlgebra; LinearIndependent F c) →
      (∀ k, A.ToOverOpensCondition (A.levelMapImpl u N M) (f k) (h k) V) → (∀ z ∈ V, ∑ k, c k * h k z = 0) →
      ∀ k, f k = 0 := by
  let := σ.toAlgebra
  intro n
  induction n with
  | zero => intro c f h V _ _ _ _ _ k; exact k.elim0
  | succ n ih =>
    intro c f h V hV hNeInProof hc hf hsum
    by_cases hfi : LinearIndependent F f
    · exact absurd (hI F A σ U t u N M hM hu hN (n + 1) c f h V hV hNeInProof hfi hf hsum 0)
        (hc.ne_zero 0)
    obtain ⟨g, hg, i, hgi⟩ := Fintype.not_linearIndependent_iff.mp hfi
    let b : Fin n → F := fun j => -g (i.succAbove j) / g i
    have hfi' : f i = ∑ j, algebraMap F A.functionField (b j) * f (i.succAbove j) := by
      rw [Fin.sum_univ_succAbove _ i] at hg
      have h1 : g i • f i = -∑ j, g (i.succAbove j) • f (i.succAbove j) :=
        eq_neg_of_add_eq_zero_left hg
      rw [← inv_smul_smul₀ hgi (f i), h1, smul_neg, Finset.smul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [smul_smul, ← neg_smul, Algebra.smul_def]
      congr 2
      simp only [b]
      ring
    have hfv := algebraMapGtSum A _ b hfi' (hf i) fun j => hf (i.succAbove j)
    let c' : Fin n → ℂ := fun j => c (i.succAbove j) + σ (b j) * c i
    have hsum' : ∀ z ∈ V, ∑ j, c' j * h (i.succAbove j) z = 0 := by
      intro z hz
      have h2 := hsum z hz
      rw [Fin.sum_univ_succAbove _ i, hfv z hz, Finset.mul_sum] at h2
      rw [← h2, add_comm, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [c']
      ring
    have hc' : LinearIndependent F c' := by
      refine Fintype.linearIndependent_iff.mpr fun μ hμ j => ?_
      let ν : Fin (n + 1) → F := Fin.insertNth i (∑ j, μ j * b j) μ
      have key : ∑ k, ν k • c k = ∑ j, μ j • c' j := by
        rw [Fin.sum_univ_succAbove _ i]
        simp only [ν, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove, c',
          Algebra.smul_def, RingHom.algebraMap_toAlgebra, map_sum, map_mul, mul_add,
          Finset.sum_add_distrib, Finset.sum_mul]
        rw [add_comm]
        congr 1
        refine Finset.sum_congr rfl fun k _ => ?_
        ring
      rw [hμ] at key
      have h3 := Fintype.linearIndependent_iff.mp hc ν key (i.succAbove j)
      simpa [ν] using h3
    have ih' := ih c' (fun j => f (i.succAbove j)) (fun j => h (i.succAbove j)) V hV hNeInProof hc'
      (fun j => hf (i.succAbove j)) hsum'
    intro k
    rcases Fin.eq_self_or_eq_succAbove i k with rfl | ⟨j, rfl⟩
    · rw [hfi']
      simp [ih']
    · exact ih' j

theorem abelianVariety_2 : ArithmeticAbelianHeightsCondition_133 :=
  fun hI F _ A σ U t u N M hM hu hN => functionFieldDim hI F A σ U t u N M hM hu hN

end Arithmetic.AbelianHeights
