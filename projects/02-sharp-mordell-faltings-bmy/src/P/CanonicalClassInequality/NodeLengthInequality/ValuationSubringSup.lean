import P.CanonicalClassInequality.NodeLengthInequality.Uniform
import P.CanonicalClassInequality.NodeLengthInequality.ToFunMatrixZMod

noncomputable section

namespace Arithmetic.Parshin.CanonicalClassInequality

open Module FunctionFieldCurves
open scoped NNReal Classical

namespace DistConditionCountCondition

variable {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F]

theorem algebraMapIdentity_502 (j : CommAlgebraMapNeTopData Ω F F) (a : Ω) : j.σ.symm (algebraMap Ω F a) = algebraMap Ω F (j.τ.symm a) :=
  j.symm.comm a

theorem comapEqV (σ : F ≃+* F) (V : ValuationSubring F) :
    (V.comap σ.symm.toRingHom).comap σ.toRingHom = V := by
  ext a
  simp [ValuationSubring.mem_comap]

theorem maxEqComap (V : ValuationSubring F) (f : F →+* F) (x : F) :
    ∃ w, max 1 ((V.comap f).valuation x) = (V.comap f).valuation w ∧
      max 1 (V.valuation (f x)) = V.valuation (f w) := by
  by_cases h : V.valuation (f x) ≤ V.valuation (f 1)
  · have h' := (comapIffValuation_18 V f x 1).2 h
    simp only [map_one] at h h'
    exact ⟨1, by rw [max_eq_left h', map_one], by rw [max_eq_left h, map_one, map_one]⟩
  · have h' : ¬ (V.comap f).valuation x ≤ (V.comap f).valuation 1 := fun h' => h ((comapIffValuation_18 V f x 1).1 h')
    simp only [map_one] at h h'
    exact ⟨x, max_eq_right (not_le.1 h').le, max_eq_right (not_le.1 h).le⟩

theorem comapEqSup (W : ValuationSubring F) (f : F →+* F) {ι : Type} (s : Finset ι) (g : ι → F) (q : F)
    (h : W.valuation (f q) = s.sup fun i => W.valuation (f (g i))) :
    (W.comap f).valuation q = s.sup fun i => (W.comap f).valuation (g i) := by
  obtain ⟨a, -, h0, h1⟩ := supEqComap W f s g
  rw [h0, comapIffValuation_16, ← h1, h]

variable [IrreducibleSubmoduleCondition Ω F] (hC : CardInjectiveSupportMonomialPrimes) (j : CommAlgebraMapNeTopData Ω F F)

include hC in
theorem injectiveIdentityIff (P : PlaceImpl Ω F) (m : ℤ) (f : F) : (P.injectiveIdentity_2 j).oneLeFinrank m (j.σ f) ↔ P.oneLeFinrank m f := by
  have h := (hC.ratFunc_12 Ω F F j P f).1
  rw [PlaceImpl.oneLeFinrank, PlaceImpl.oneLeFinrank, h, EmbeddingLike.map_eq_zero_iff]

include hC in
theorem algebraMapRingEquivEq_2 (X : Frame Ω F) (hx : j.σ X.x = X.x) (f : F) : X.D (j.σ f) = j.σ (X.D f) := by
  let D' : Derivation Ω F F :=
    { toFun := fun g => j.σ (X.D (j.σ.symm g))
      map_add' := fun g g' => by simp
      map_smul' := fun c g => by
        simp only [Algebra.smul_def, map_mul, algebraMapIdentity_502, Derivation.leibniz, X.D.map_algebraMap, RingHom.id_apply]
        simp [j.comm]
      map_one_eq_zero' := by simp
      leibniz' := fun g g' => by
        simp only [LinearMap.coe_mk, AddHom.coe_mk, map_mul, Derivation.leibniz, smul_eq_mul, map_add,
          RingEquiv.apply_symm_apply] }
  have hx' : j.σ.symm X.x = X.x := j.σ.symm_apply_eq.2 hx.symm
  have h1 : D' X.x = 1 := by
    change j.σ (X.D (j.σ.symm X.x)) = 1
    rw [hx', X.hD, map_one]
  have h := hC.derivationCondition Ω F X.D D' X.x X.hD
  rw [h1, one_smul] at h
  have := congrArg (fun δ : Derivation Ω F F => δ (j.σ f)) h
  change j.σ (X.D (j.σ.symm (j.σ f))) = X.D (j.σ f) at this
  rw [RingEquiv.symm_apply_apply] at this
  exact this.symm

include hC in
theorem injectiveIdentityIdentity (X : Frame Ω F) (hx : j.σ X.x = X.x) (P : PlaceImpl Ω F) : X.K (P.injectiveIdentity_2 j) = X.K P := by
  have hz := P.evalIdentity_6 hC.ratFunc_3
  have hz' : (P.injectiveIdentity_2 j).valuationIdentity (j.σ P.aevalIff_4) = 1 := by rw [(hC.ratFunc_12 Ω F F j P _).1, hz]
  rw [hC.ratFunc_9 Ω F X P _ hz, hC.ratFunc_9 Ω F X _ _ hz', algebraMapRingEquivEq_2 hC j X hx, (hC.ratFunc_12 Ω F F j P _).1]

include hC in
theorem coeffIff_2 (X : Frame Ω F) (hx : j.σ X.x = X.x) (m : ℤ) (q : F) : j.σ q ∈ X.R m 0 ↔ q ∈ X.R m 0 := by
  simp only [Frame.R, add_zero]
  rw [hC.placeCondition Ω F, hC.placeCondition Ω F]
  constructor
  · intro h P
    have := h (P.injectiveIdentity_2 j)
    rwa [Finsupp.smul_apply, injectiveIdentityIdentity hC j X hx, ← Finsupp.smul_apply, injectiveIdentityIff hC j] at this
  · intro h P'
    obtain ⟨P, rfl⟩ := (PlaceImpl.bijectivePlace j).2 P'
    rw [Finsupp.smul_apply, injectiveIdentityIdentity hC j X hx, ← Finsupp.smul_apply, injectiveIdentityIff hC j]
    exact h P

include hC in
theorem sumIdentity_512 (X : Frame Ω F) (hx : j.σ X.x = X.x) (μ : PlaceImpl Ω F → ℝ) (m : ℤ) {q : F} (hq : q ≠ 0) :
    sumInProof_4 X (fun y => μ (y.injectiveIdentity_2 j.symm)) m (j.σ q) = sumInProof_4 X μ m q := by
  have hinj := (PlaceImpl.bijectivePlace j).1
  have hq' : j.σ q ≠ 0 := by simpa using hq
  have key : evalLePow Ω (j.σ q) + m • X.K = Finsupp.mapDomain (PlaceImpl.injectiveIdentity_2 j) (evalLePow Ω q + m • X.K) := by
    ext P'
    obtain ⟨P, rfl⟩ := (PlaceImpl.bijectivePlace j).2 P'
    rw [Finsupp.mapDomain_apply_of_injective hinj, Finsupp.add_apply, Finsupp.add_apply, Finsupp.smul_apply,
      Finsupp.smul_apply, injectiveIdentityIdentity hC j X hx, valuationIdentityIdentity_4 hC.ratFunc_4 hq', valuationIdentityIdentity_4 hC.ratFunc_4 hq,
      (hC.ratFunc_12 Ω F F j P q).1]
  unfold sumInProof_4
  rw [key, Finsupp.sum_mapDomain_index_inj hinj]
  simp only [PlaceImpl.injectiveIdentityEqP]

end DistConditionCountCondition

open DistConditionCountCondition in
theorem valuationSubringSup : BoundedDegreeCondition_13 := by
  intro kt L Ω F _ _ _ _ _ _ t _ _ ρ r E η ξ _ j hj b b' n d μ 𝒱 z algebraMapInProof_147 hc
  have hC := kt.aevalEqAlgebraMap
  have hx : j.σ E.X.x = E.X.x := hj.x
  have hl : ∀ W : ValuationSubring F, E.l.sup W.valuation = E.l.sup fun q => W.valuation (j.σ q) :=
    fun W => Finset.sup_congr rfl fun q hq => by rw [hj.l q hq]
  have back : ∀ {ι : Type} (s : Finset ι) (g : ι → F) (q : F) (V : ValuationSubring F),
      (V.comap j.σ.symm.toRingHom).valuation (j.σ q) =
        (s.sup fun i => (V.comap j.σ.symm.toRingHom).valuation (j.σ (g i))) →
      V.valuation q = s.sup fun i => V.valuation (g i) := by
    intro ι s g q V h
    have := comapEqSup (V.comap j.σ.symm.toRingHom) j.σ.toRingHom s g q h
    rwa [comapEqV] at this
  refine ⟨fun y => μ (y.injectiveIdentity_2 j.symm), 𝒱.image fun V => V.comap j.σ.symm.toRingHom,
    ⟨?_, ?_, ?_, ?_, ?_⟩, fun m q hq => sumIdentity_512 hC j E.X hx μ m hq⟩
  ·
    intro V hV a ha
    obtain ⟨V₀, locInl, rfl⟩ := Finset.mem_image.1 hV
    rw [ValuationSubring.mem_comap]
    change j.σ.symm (algebraMap Ω F a) ∈ V₀
    rw [algebraMapIdentity_502]
    apply hc.theoremProved V₀ locInl
    rw [algebraMapInProof_147, RingEquiv.apply_symm_apply]
    exact ha
  ·
    intro y V hV
    have hy : (y.injectiveIdentity_2 j.symm).injectiveIdentity_2 j = y := PlaceImpl.injectiveIdentityEqQ j y
    have locInl : ∀ f, f ∈ V.comap j.σ.toRingHom ↔ (y.injectiveIdentity_2 j.symm).oneLeFinrank 0 f ∧
        b'.1 ((y.injectiveIdentity_2 j.symm).val f) ≤ 1 := by
      intro f
      have h1 := injectiveIdentityIff hC j (y.injectiveIdentity_2 j.symm) 0 f
      have h2 := (hC.ratFunc_12 Ω F F j (y.injectiveIdentity_2 j.symm) f).2
      rw [hy] at h1 h2
      rw [ValuationSubring.mem_comap]
      change j.σ f ∈ V ↔ _
      rw [hV, h1, h2, algebraMapInProof_147]
    obtain ⟨c, hc0, hlg, hle⟩ := hc.depth _ _ locInl
    refine ⟨j.τ c, (map_ne_zero j.τ).2 hc0, ?_, ?_⟩
    · rw [← algebraMapInProof_147]
      exact hlg
    · obtain ⟨as, -, hs0, hs1⟩ := supEqComap V j.σ.toRingHom d fun i => i.s
      obtain ⟨elimMono, -, hg0, hg1⟩ := supEqComap V j.σ.toRingHom d fun i => i.g.2
      obtain ⟨al, -, hAlgebraMapNeZero, hl1Impl⟩ := supEqComap V j.σ.toRingHom E.l id
      obtain ⟨w, hw0, hw1⟩ := maxEqComap V j.σ.toRingHom (algebraMap Ω F t)
      have ht : algebraMap Ω F t = j.σ (algebraMap Ω F t) := by rw [j.comm, hj.base]
      have key : (V.comap j.σ.toRingHom).valuation ((algebraMap Ω F c * as) ^ 3 * al) ≤
          (V.comap j.σ.toRingHom).valuation (elimMono ^ 3 * w ^ E.k) := by
        simp only [map_mul, map_pow]
        rw [← hs0, ← hg0, ← hw0, ← hAlgebraMapNeZero]
        exact hle
      have keyImpl := (comapIffValuation_18 V j.σ.toRingHom _ _).1 key
      simp only [map_mul, map_pow] at keyImpl
      change (V.valuation (algebraMap Ω F (j.τ c)) * injectiveIdentity (d.image (ExplicitConstantsFormCarrier.valuationStrictBound j)) V) ^ 3 * E.l.sup V.valuation ≤
        mvPolynomialPolynomial_3 (d.image (ExplicitConstantsFormCarrier.valuationStrictBound j)) V ^ 3 * (max 1 (V.valuation (algebraMap Ω F t))) ^ E.k
      rw [injectiveIdentity, mvPolynomialPolynomial_3, Finset.sup_image, Finset.sup_image, hl V, ← j.comm]
      conv_rhs => rw [ht]
      exact (le_of_eq_of_le (by rw [← hs1, ← hl1Impl]; rfl) keyImpl).trans (le_of_eq (by rw [← hg1, ← hw1]; rfl))
  ·
    intro q hq hq0Impl hV
    have hq' : j.σ (j.σ.symm q) = q := RingEquiv.apply_symm_apply _ _
    have hNeInProof : j.σ.symm q ≠ 0 := by simpa using hq0Impl
    rw [← hq', sumIdentity_512 hC j E.X hx μ _ hNeInProof]
    refine hc.top _ ((coeffIff_2 hC j E.X hx _ _).1 (by rw [hq']; exact hq)) hNeInProof fun V locInl => back d _ _ V ?_
    rw [hq', hV _ (Finset.mem_image_of_mem _ locInl), mvPolynomialPolynomial_3, Finset.sup_image]
    rfl
  ·
    intro q hq hq0Impl hV
    have hq' : j.σ (j.σ.symm q) = q := RingEquiv.apply_symm_apply _ _
    have hNeInProof : j.σ.symm q ≠ 0 := by simpa using hq0Impl
    rw [← hq', sumIdentity_512 hC j E.X hx μ _ hNeInProof]
    refine hc.twist _ ((coeffIff_2 hC j E.X hx _ _).1 (by rw [hq']; exact hq)) hNeInProof fun V locInl => back d _ _ V ?_
    rw [hq', hV _ (Finset.mem_image_of_mem _ locInl), injectiveIdentity, Finset.sup_image]
    rfl
  ·
    intro q hq hq0Impl hV
    have hq' : j.σ (j.σ.symm q) = q := RingEquiv.apply_symm_apply _ _
    have hNeInProof : j.σ.symm q ≠ 0 := by simpa using hq0Impl
    rw [← hq', sumIdentity_512 hC j E.X hx μ _ hNeInProof]
    refine hc.can _ ((coeffIff_2 hC j E.X hx _ _).1 (by rw [hq']; exact hq)) hNeInProof fun V locInl => ?_
    have := back E.l id (j.σ.symm q) V (by rw [hq', hV _ (Finset.mem_image_of_mem _ locInl), hl]; rfl)
    exact this

end Arithmetic.Parshin.CanonicalClassInequality
