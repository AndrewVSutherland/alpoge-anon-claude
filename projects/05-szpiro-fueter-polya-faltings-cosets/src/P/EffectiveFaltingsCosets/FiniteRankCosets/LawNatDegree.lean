module
public import P.EffectiveFaltingsCosets.FiniteRankCosets.MvPolynomialHomogeneousCondition

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent.PolynomialConditionCondition_2
open Polynomial

variable {κ : Type} [Field κ] {r n : ℕ} {law : Fin n → Fin (r + 1) → MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) κ}
  {V : Type} [AddCommGroup V] (c : LawMvPolynomialExistsPointFixingData law V) {q : ℕ} {π : Module.End ℤ V}

theorem powGt_65 (hπ : ∀ v x, c.Has v x → c.Has (π v) fun l => x l ^ q) (i : ℕ) {v : V}
    {x : Fin (r + 1) → κ} (h : c.Has v x) : c.Has ((π ^ i) v) fun l => x l ^ q ^ i := by
  induction i with
  | zero => simpa using h
  | succ i ih =>
    rw [pow_succ', Module.End.mul_apply]
    convert hπ _ _ ih using 1
    funext l
    rw [← pow_mul, pow_succ]

theorem powIdentity_871 (hπ : ∀ v x, c.Has v x → c.Has (π v) fun l => x l ^ q) (hq : 2 ≤ q) {j : ℕ} (hj : j ≠ 0) :
    {v : V | (π ^ j) v = v}.Finite := by
  classical
  have hQ : 1 < q ^ j := Nat.one_lt_pow hj (by omega)
  have hNeInProof : (X ^ (q ^ j) - X : κ[X]) ≠ 0 := by
    intro h
    have := congrArg (fun P => coeff P (q ^ j)) h
    simp only [coeff_sub, coeff_X_pow, if_pos rfl, coeff_X, coeff_zero] at this
    rw [if_neg (ne_of_lt hQ)] at this
    norm_num at this
  let T := (X ^ (q ^ j) - X : κ[X]).roots.toFinset
  refine (Set.finite_iUnion (fun y : Fin (r + 1) → T =>
    Set.Subsingleton.finite (s := {v : V | c.Has v fun l => (y l : κ)}) fun v hvImpl w hw => c.ext hvImpl hw)).subset ?_
  intro v hvImpl
  obtain ⟨x, hx⟩ := c.existsPoint v
  obtain ⟨o, ho⟩ := Function.ne_iff.1 (c.ne_zero hx)
  have ho' : x o ≠ 0 := by simpa using ho
  have hx' : c.Has v ((x o)⁻¹ • x) := (c.etaleCoordinatesIff hx).2 ⟨(x o)⁻¹, inv_ne_zero ho', rfl⟩
  have hxo : ((x o)⁻¹ • x) o = 1 := by simp [ho']
  have h2 := powGt_65 c hπ j hx'
  rw [show (π ^ j) v = v from hvImpl] at h2
  obtain ⟨c₀, -, hc₀⟩ := (c.etaleCoordinatesIff hx').1 h2
  have h1 : c₀ = 1 := by simpa [hxo] using (congrFun hc₀ o).symm
  have hmem : ∀ l, ((x o)⁻¹ • x) l ∈ T := by
    intro l
    rw [Multiset.mem_toFinset, mem_roots hNeInProof]
    have := congrFun hc₀ l
    simp only [h1, one_smul] at this
    simp only [IsRoot.def, eval_sub, eval_pow, eval_X, this, sub_self]
  exact Set.mem_iUnion.2 ⟨fun l => ⟨_, hmem l⟩, hx'⟩

theorem valueEqZero_579 {W : Type} [AddCommGroup W] (φ : W →+ V) (hdivImpl : NumberFieldCondition (⊤ : AddSubgroup W))
    (hfin : (Set.range φ).Finite) (w : W) : φ w = 0 := by
  haveI : Finite φ.range := Set.Finite.to_subtype (by rw [AddMonoidHom.coe_range]; exact hfin)
  obtain ⟨w', -, hw'⟩ := hdivImpl (Nat.card φ.range) Nat.card_pos.ne' w (AddSubgroup.mem_top w)
  have := card_nsmul_eq_zero' (G := φ.range) (x := ⟨φ w', w', rfl⟩)
  rw [← hw', map_nsmul]
  simpa using congrArg Subtype.val this

theorem dNeMvPolynomial (p : ℚ[X]) :
    ∃ (P : ℤ[X]) (k : ℤ), k ≠ 0 ∧ P.map (algebraMap ℤ ℚ) = C (algebraMap ℤ ℚ k) * p := by
  obtain ⟨b, hb, h⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors ℤ) p
  refine ⟨IsLocalization.integerNormalization (nonZeroDivisors ℤ) p, b, nonZeroDivisors.ne_zero hb, ?_⟩
  rw [h, ← smul_eq_C_mul, algebraMap_smul]

end Corollaries.LogCotangent.PolynomialConditionCondition_2

namespace Corollaries.LogCotangent
open Polynomial PolynomialConditionCondition_2

theorem lawNatDegree : PolynomialConditionCondition_2 := by
  intro absoluteValueInProof_13 κ _ _ r n law V _ c q π hq hπ W _ s f hf hdivImpl isOfFinAddOrderInProof_6 hfin
  classical
  have hex : ∃ k, ∃ F : ℤ[X], F ≠ 0 ∧ F.natDegree = k ∧ ∀ w, aeval π F (f w) = 0 := by
    obtain ⟨F, hF, hContinuousIdentity⟩ := absoluteValueInProof_13 κ r n law V c q π hq hπ W s f hf hdivImpl isOfFinAddOrderInProof_6 hfin
    exact ⟨_, F, hF, rfl, hContinuousIdentity⟩
  obtain ⟨F, hF0, finiteDimensionalInProof_43, hContinuousIdentity⟩ := Nat.find_spec hex
  have hminImpl : ∀ G : ℤ[X], G ≠ 0 → (∀ w, aeval π G (f w) = 0) → F.natDegree ≤ G.natDegree := by
    intro G hG submoduleInProof_679
    rw [finiteDimensionalInProof_43]
    exact Nat.find_min' hex ⟨G, hG, rfl, submoduleInProof_679⟩
  refine ⟨F, fun j hj => ?_, hContinuousIdentity⟩
  have hinjImpl : Function.Injective (algebraMap ℤ ℚ) := (algebraMap ℤ ℚ).injective_int
  have hinj : Function.Injective (Polynomial.map (algebraMap ℤ ℚ)) := map_injective _ hinjImpl
  by_cases hcop : IsCoprime (F.map (algebraMap ℤ ℚ)) ((X ^ j - 1 : ℤ[X]).map (algebraMap ℤ ℚ))
  · obtain ⟨a', b', hab⟩ := hcop
    obtain ⟨a, isNonarchimedeanFactorial, hka, ha⟩ := dNeMvPolynomial a'
    obtain ⟨b, cardFactorial, hkbImpl, hb⟩ := dNeMvPolynomial b'
    refine ⟨C cardFactorial * a, C isNonarchimedeanFactorial * b, isNonarchimedeanFactorial * cardFactorial, mul_ne_zero hka hkbImpl, hinj ?_⟩
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, ha, hb, map_mul, C_mul]
    linear_combination (C (algebraMap ℤ ℚ isNonarchimedeanFactorial) * C (algebraMap ℤ ℚ cardFactorial)) * hab
  · exfalso
    have hF' : F.map (algebraMap ℤ ℚ) ≠ 0 := fun h => hF0 (hinj (by rw [h, Polynomial.map_zero]))
    obtain ⟨z, hzu, hz0Impl, ⟨F₁', hHhNonunits⟩, ⟨h', hh'⟩⟩ : ∃ z : ℚ[X], z ∈ nonunits ℚ[X] ∧ z ≠ 0 ∧
        z ∣ F.map (algebraMap ℤ ℚ) ∧ z ∣ (X ^ j - 1 : ℤ[X]).map (algebraMap ℤ ℚ) := by
      by_contra! H
      exact hcop (EuclideanDomain.isCoprime_of_dvd (fun h => hF' h.1) fun z hz hz0Impl iooCarrier_4 => H z hz hz0Impl iooCarrier_4)
    have hHFDistinct : F₁' ≠ 0 := by rintro rfl; exact hF' (by rw [hHhNonunits, mul_zero])
    have hCoeffMembership_2 : 0 < z.natDegree := by
      rw [Nat.pos_iff_ne_zero]
      intro h0
      obtain ⟨x, rfl⟩ := natDegree_eq_zero.1 h0
      exact hzu (isUnit_C.2 (isUnit_iff_ne_zero.2 fun hx => hz0Impl (by rw [hx, C_0])))
    obtain ⟨F₁, k₁, hk₁, hF₁⟩ := dNeMvPolynomial F₁'
    obtain ⟨H, hMap, hLogIdentity_7, hH⟩ := dNeMvPolynomial h'
    have hrel : C hMap * ((X ^ j - 1) * F₁) = C k₁ * (H * F) := by
      apply hinj
      simp only [Polynomial.map_mul, Polynomial.map_C, hF₁, hH]
      rw [hHhNonunits, hh']
      ring
    have hAlgebraMapNeHinj : algebraMap ℤ ℚ k₁ ≠ 0 := fun h => hk₁ (hinjImpl (by rw [h, map_zero]))
    have hFinrankNeFinrankPos : F₁ ≠ 0 := by
      rintro rfl
      rw [Polynomial.map_zero] at hF₁
      exact mul_ne_zero (C_ne_zero.2 hAlgebraMapNeHinj) hHFDistinct hF₁.symm
    set G := C hMap * F₁
    have hG0Impl : G ≠ 0 := mul_ne_zero (C_ne_zero.2 hLogIdentity_7) hFinrankNeFinrankPos
    have hRenameIdentity : G.natDegree < F.natDegree := by
      have e1 : F₁.natDegree = F₁'.natDegree := by
        rw [← natDegree_map_eq_of_injective hinjImpl F₁, hF₁, natDegree_C_mul hAlgebraMapNeHinj]
      have e2 : F.natDegree = z.natDegree + F₁'.natDegree := by
        rw [← natDegree_map_eq_of_injective hinjImpl F, hHhNonunits, natDegree_mul hz0Impl hHFDistinct]
      have e3Impl : G.natDegree ≤ F₁.natDegree := natDegree_C_mul_le _ _
      omega
    have hfix : ∀ w, (π ^ j) (aeval π G (f w)) = aeval π G (f w) := by
      intro w
      have h1 : aeval π ((X ^ j - 1) * G) (f w) = 0 := by
        have e : (X ^ j - 1) * G = C k₁ * H * F := by
          simp only [G]
          linear_combination hrel
        rw [e, map_mul, Module.End.mul_apply, hContinuousIdentity, map_zero]
      rw [map_mul, Module.End.mul_apply] at h1
      simpa [sub_eq_zero] using h1
    have hfin' : (Set.range ((aeval π G).toAddMonoidHom.comp f)).Finite := by
      refine (powIdentity_871 c hπ hq hj).subset ?_
      rintro _ ⟨w, rfl⟩
      exact hfix w
    have submoduleInProof_679 : ∀ w, aeval π G (f w) = 0 := fun w =>
      valueEqZero_579 _ hdivImpl hfin' w
    exact absurd (hminImpl G hG0Impl submoduleInProof_679) (not_le.2 hRenameIdentity)

end Corollaries.LogCotangent
