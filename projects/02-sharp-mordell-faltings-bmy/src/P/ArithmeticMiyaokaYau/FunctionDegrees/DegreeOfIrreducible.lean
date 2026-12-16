import P.ArithmeticMiyaokaYau.FunctionDegrees.FDvdR
import P.ArithmeticMiyaokaYau.FunctionDegrees.Ext
noncomputable section
namespace Arithmetic.EffectiveFormImpl.IrreducibleIrreducibleIffTheory
open MvPolynomial FunctionFieldCurves IntermediateField

abbrev equivPerm : Equiv.Perm (Fin 2) := Equiv.swap 0 1

theorem aevalIdentity_109 {K : Type} [CommRing K] [Algebra ℂ K] (a b : K) (f : MvPolynomial (Fin 2) ℂ) :
    aeval ![a, b] (rename equivPerm f) = aeval ![b, a] f := by
  rw [aeval_rename, show (![a, b] ∘ equivPerm : Fin 2 → K) = ![b, a] from by funext j; fin_cases j <;> rfl]

theorem irreducibleRename {G : MvPolynomial (Fin 2) ℂ} (hG : Irreducible G) : Irreducible (rename equivPerm G) :=
  (MulEquiv.irreducible_iff (renameEquiv ℂ equivPerm).toMulEquiv).2 hG

theorem renameEqF (f : MvPolynomial (Fin 2) ℂ) : rename equivPerm (rename equivPerm f) = f := by
  rw [rename_rename]
  have : (equivPerm ∘ equivPerm : Fin 2 → Fin 2) = id := by funext j; fin_cases j <;> rfl
  rw [this, rename_id_apply]

theorem gDvdH_3 {G H : MvPolynomial (Fin 2) ℂ} (h : rename equivPerm G ∣ rename equivPerm H) : G ∣ H := by
  have := map_dvd (rename equivPerm : MvPolynomial (Fin 2) ℂ →ₐ[ℂ] MvPolynomial (Fin 2) ℂ) h
  rwa [renameEqF, renameEqF] at this

theorem withLpIdentity {K : Type} (z : Fin 2 → K) : ![z 0, z 1] = z := by
  funext j; fin_cases j <;> rfl

theorem rangeNotMem_2 (C : FieldAlgTopParData) : ∃ j, ∀ c : ℂ, C.z j ≠ algebraMap ℂ C.K c := by
  by_contra h
  push Not at h
  obtain ⟨x, hx, -⟩ := C.aevalEqAlgebraMap.heightOneSpectrumEqAsIdeal
  have hle : adjoin ℂ (Set.range C.z) ≤ ⊥ := by
    rw [adjoin_le_iff]
    rintro _ ⟨j, rfl⟩
    obtain ⟨c, hc⟩ := h j
    rw [hc]; exact IntermediateField.algebraMap_mem _ c
  rw [C.top] at hle
  have hxb : x ∈ (⊥ : IntermediateField ℂ C.K) := hle (mem_top (x := x))
  obtain ⟨c, rfl⟩ := mem_bot.1 hxb
  exact hx (isAlgebraic_algebraMap c)

theorem gDvdH_2 (C : FieldAlgTopParData) {G : MvPolynomial (Fin 2) ℂ} (hG : Irreducible G)
    (h0 : aeval C.z G = 0) {H : MvPolynomial (Fin 2) ℂ} (hH : aeval C.z H = 0) : G ∣ H := by
  rw [← withLpIdentity C.z] at h0 hH
  by_cases h1 : ∀ c : ℂ, C.z 1 ≠ algebraMap ℂ C.K c
  · exact fDvdR _ _ (transcendentalInProof_3 h1) hG h0 hH
  · obtain ⟨j, hj⟩ := rangeNotMem_2 C
    have hj0 : j = 0 := by
      fin_cases j
      · rfl
      · exact absurd hj h1
    subst hj0
    apply gDvdH_3
    refine fDvdR (C.z 1) (C.z 0) (transcendentalInProof_3 hj) (irreducibleRename hG) ?_ ?_
    · rw [aevalIdentity_109]; exact h0
    · rw [aevalIdentity_109]; exact hH

theorem mvPolynomialNeZero_13 (c : ℂ) : (X 1 - MvPolynomial.C c : MvPolynomial (Fin 2) ℂ) ≠ 0 := by
  intro h
  have := congrArg (eval ![0, c + 1]) h
  simp at this

theorem mvPolynomialEqZero_57 (c : ℂ) : (X 1 - MvPolynomial.C c : MvPolynomial (Fin 2) ℂ).degreeOf 0 = 0 := by
  apply Nat.eq_zero_of_le_zero
  refine (degreeOf_sub_le _ _ _).trans ?_
  simp [degreeOf_X, degreeOf_C]

theorem degreeOfBound {G H : MvPolynomial (Fin 2) ℂ} (h : G ∣ H) (hH : H ≠ 0) (j : Fin 2) :
    G.degreeOf j ≤ H.degreeOf j := by
  obtain ⟨r, rfl⟩ := h
  rw [degreeOf_mul_eq (left_ne_zero_of_mul hH) (right_ne_zero_of_mul hH)]
  omega

section
variable {K : Type} [Field K] [Algebra ℂ K] (z : Fin 2 → K) (G : MvPolynomial (Fin 2) ℂ)

theorem cardBound_37 (hG : Irreducible G) (hkerImpl : ∀ f, aeval z f = 0 ↔ G ∣ f)
    (htop : adjoin ℂ (Set.range z) = ⊤) (hdegImpl : 0 < G.degreeOf 0) :
    Transcendental ℂ (z 1) ∧ FiniteDimensional ℂ⟮z 1⟯ K := by
  have htrImpl : Transcendental ℂ (z 1) := by
    intro ha
    obtain ⟨c, hc⟩ := xEqAlgebraMap_3 ha
    have hd : G ∣ X 1 - MvPolynomial.C c := (hkerImpl _).1 (by simp [hc])
    have := degreeOfBound hd (mvPolynomialNeZero_13 c) 0
    rw [mvPolynomialEqZero_57] at this
    omega
  refine ⟨htrImpl, ?_⟩
  let F := ℂ⟮z 1⟯
  let w : F := ⟨z 1, mem_adjoin_simple_self ℂ (z 1)⟩
  let φ : MvPolynomial (Fin 1) ℂ →+* F := (aeval fun _ : Fin 1 => w).toRingHom
  have hcomp : (algebraMap F K).comp φ = (aeval fun _ : Fin 1 => z 1).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro r; simp [φ]
    · intro i; simp [φ, w]
  have hinj : Function.Injective ((algebraMap F K).comp φ) := by
    rw [hcomp]
    have h := (algebraicIndependent_unique_type_iff (ι := Fin 1) (x := fun _ : Fin 1 => z 1)).2 htrImpl
    exact algebraicIndependent_iff_injective_aeval.1 h
  have hφ : Function.Injective φ := fun a b h => hinj (by simp only [RingHom.comp_apply, h])
  let P := (finSuccEquiv ℂ 1 G).map φ
  have hP0 : P ≠ 0 := by
    intro h
    have : finSuccEquiv ℂ 1 G = 0 :=
      Polynomial.map_injective φ hφ (by rw [Polynomial.map_zero]; exact h)
    exact hG.ne_zero ((finSuccEquiv ℂ 1).injective (by rw [this, map_zero]))
  have hPe : Polynomial.aeval (z 0) P = 0 := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_map, hcomp, ← aevalEqFinSuccEquiv, withLpIdentity]
    exact (hkerImpl G).2 dvd_rfl
  have ha : IsAlgebraic F (z 0) := ⟨P, hP0, hPe⟩
  have hint : IsIntegral F (z 0) := ha.isIntegral
  have hfd : FiniteDimensional F F⟮z 0⟯ := adjoin.finiteDimensional hint
  have htop' : F⟮z 0⟯ = ⊤ := by
    apply restrictScalars_injective ℂ
    rw [adjoin_simple_adjoin_simple, restrictScalars_top, ← htop]
    congr 1
    ext a
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_range, Fin.exists_fin_two]
    tauto
  rw [htop'] at hfd
  exact LinearEquiv.finiteDimensional (topEquiv (F := F) (E := K)).toLinearEquiv

theorem degreeOfCardBound (hG : Irreducible G) (hkerImpl : ∀ f, aeval z f = 0 ↔ G ∣ f)
    (htop : adjoin ℂ (Set.range z) = ⊤) : IrreducibleSubmoduleCondition ℂ K := by
  refine ⟨inferInstance, inferInstance, ?_⟩
  by_cases h0 : 0 < G.degreeOf 0
  · exact ⟨z 1, cardBound_37 z G hG hkerImpl htop h0⟩
  · have h1 : 0 < G.degreeOf 1 := by
      by_contra h1
      have hj : ∀ j, G.degreeOf j ≤ 0 := by
        intro j; fin_cases j
        · exact Nat.le_of_not_lt h0
        · exact Nat.le_of_not_lt h1
      have hc := coeffEqP G 0 hj
      simp [mNePolynomial] at hc
      rw [← hc] at hG
      exact hG.not_isUnit ((isUnitIffAlgebraMap _).2 ⟨_, fun h => hG.ne_zero (by rw [h, map_zero]), rfl⟩)
    have hd : 0 < (rename equivPerm G).degreeOf 0 := by
      have := degreeOf_rename_of_injective (Equiv.injective equivPerm) (p := G) 1
      rw [show equivPerm 1 = 0 from rfl] at this
      rw [this]; exact h1
    have hkerImpl_2 : ∀ f, aeval (z ∘ equivPerm) f = 0 ↔ rename equivPerm G ∣ f := by
      intro f
      rw [← aeval_rename, hkerImpl]
      constructor
      · intro h; have := map_dvd (rename equivPerm : MvPolynomial (Fin 2) ℂ →ₐ[ℂ] _) h; rwa [renameEqF] at this
      · intro h; have := map_dvd (rename equivPerm : MvPolynomial (Fin 2) ℂ →ₐ[ℂ] _) h; rwa [renameEqF] at this
    have htop' : adjoin ℂ (Set.range (z ∘ equivPerm)) = ⊤ := by
      rw [Set.range_comp, Equiv.range_eq_univ, Set.image_univ, htop]
    exact ⟨z 0, cardBound_37 (z ∘ equivPerm) (rename equivPerm G) (irreducibleRename hG) hkerImpl_2 htop' hd⟩
end

section
variable (G : MvPolynomial (Fin 2) ℂ) [hp : (Ideal.span {G}).IsPrime]

abbrev Q := MvPolynomial (Fin 2) ℂ ⧸ Ideal.span {G}

def gen (j : Fin 2) : FractionRing (Q G) := algebraMap (Q G) _ (Ideal.Quotient.mk _ (X j))

theorem aevalEqAlgebraMap_19 (f : MvPolynomial (Fin 2) ℂ) :
    aeval (gen G) f = algebraMap (Q G) (FractionRing (Q G)) (Ideal.Quotient.mk _ f) := by
  have : (aeval (gen G) : MvPolynomial (Fin 2) ℂ →ₐ[ℂ] FractionRing (Q G)) =
      (IsScalarTower.toAlgHom ℂ (Q G) (FractionRing (Q G))).comp (Ideal.Quotient.mkₐ ℂ _) :=
    MvPolynomial.algHom_ext fun i => by simp [gen]
  exact congrArg (fun φ : MvPolynomial (Fin 2) ℂ →ₐ[ℂ] FractionRing (Q G) => φ f) this

theorem aevalIff_64 (f : MvPolynomial (Fin 2) ℂ) : aeval (gen G) f = 0 ↔ G ∣ f := by
  rw [aevalEqAlgebraMap_19, ← Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem]
  constructor
  · intro h; exact IsFractionRing.injective (Q G) (FractionRing (Q G)) (by rw [h, map_zero])
  · intro h; rw [h, map_zero]

theorem adjoinEqTop_38 : adjoin ℂ (Set.range (gen G)) = ⊤ := by
  rw [eq_top_iff]
  intro k _
  obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := Q G) k
  have hm : ∀ a : Q G, algebraMap (Q G) (FractionRing (Q G)) a ∈ adjoin ℂ (Set.range (gen G)) := by
    intro a
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective a
    rw [← aevalEqAlgebraMap_19]
    apply algebra_adjoin_le_adjoin
    rw [Algebra.adjoin_range_eq_range_aeval]
    exact ⟨f, rfl⟩
  exact div_mem (hm a) (hm b)
end

def rootSharpMordellConjecture_4 (G : MvPolynomial (Fin 2) ℂ) (hG : Irreducible G) : FieldAlgTopParData :=
  haveI : (Ideal.span {G}).IsPrime := (Ideal.span_singleton_prime hG.ne_zero).2 hG.prime
  { K := FractionRing (Q G)
    aevalEqAlgebraMap := degreeOfCardBound (gen G) G hG (aevalIff_64 G) (adjoinEqTop_38 G)
    z := gen G
    top := adjoinEqTop_38 G }

theorem aevalEqZero_79 (G : MvPolynomial (Fin 2) ℂ) (hG : Irreducible G) :
    aeval (rootSharpMordellConjecture_4 G hG).z G = 0 := by
  have : (Ideal.span {G}).IsPrime := (Ideal.span_singleton_prime hG.ne_zero).2 hG.prime
  exact (aevalIff_64 G G).2 dvd_rfl

end Arithmetic.EffectiveFormImpl.IrreducibleIrreducibleIffTheory
