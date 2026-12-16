import P.BombieriLangHeights.HeightTransferSites.LogLiftCondition
import P.BombieriLangHeights.HeightTransferSites.NeIffLeSelfPowDim
import P.BombieriLangHeights.GeneralTypeModels.MvPolynomial

noncomputable section

namespace Arithmetic.LogarithmicHeights

open MvPolynomial NumberField Module Height V.SchemeSetting V.EffectiveForm HeightTransfer Hyperbolic Brody

namespace hcaseExfalso

theorem reflMapSmul {N N' : ℕ} (ι : Space N' →L[ℂ] Space N) {S : Set (Space N)} {S' : Set (Space N')}
    (hS : ∀ p ∈ S', ι p ∈ S) {L : ℝ} {p q : Space N'} (hc : Chain S' L p q) : Chain S L (ι p) (ι q) := by
  induction hc with
  | refl p c hc0 =>
    rw [map_smul]
    exact .refl _ c hc0
  | step L p X a c hX hBallMembership_5 ha hc0 _ ih =>
    rw [map_smul]
    exact .step L (ι p) (ι ∘ X) a c (ι.differentiable.comp_differentiableOn hX)
      (fun z hz => hS _ (hBallMembership_5 z hz)) ha hc0 ih

theorem impInl_2 {N N' : ℕ} (ι : Space N' →L[ℂ] Space N) {S Δ : Set (Space N)}
    {S' Δ' : Set (Space N')} (h : HyperbolicModulo S Δ) (hS : ∀ p ∈ S', ι p ∈ S)
    (hΔ : ∀ p ∈ S', ι p ∈ Δ → p ∈ Δ')
    (hinj : ∀ p ∈ S', ∀ q ∈ S', ∀ c : ℂ, ι q = c • ι p → q = c • p) : HyperbolicModulo S' Δ' := by
  intro p hp q hq hpq
  rcases h (ι p) (hS p hp) (ι q) (hS q hq) fun ε hε =>
      (hpq ε hε).imp fun L hL => ⟨hL.1, reflMapSmul ι hS hL.2⟩ with ⟨c, hc⟩ | ⟨h1, h2⟩
  · exact Or.inl ⟨c, hinj p hp q hq c hc⟩
  · exact Or.inr ⟨hΔ p hp h1, hΔ q hq h2⟩

variable {M : ℕ} {K : Type} [Field K]

open Classical in
def comapEqValuation (b : Fin (M + 1)) (w : Fin (M + 1) → K) {R : Type} [Zero R] (v : Fin (M + 1) → R) :
    Fin (M + 1) → R :=
  fun i => if w i = 0 then 0 else v (Equiv.swap 0 b i)

def basisMonomialsConstr (b : Fin (M + 1)) (w : Fin (M + 1) → K) : Space (M + 1) →L[ℂ] Space (M + 1) :=
  LinearMap.toContinuousLinearMap
    { toFun := comapEqValuation b w
      map_add' := fun u v => by
        funext i
        simp only [comapEqValuation, Pi.add_apply]
        split_ifs <;> simp
      map_smul' := fun c v => by
        funext i
        simp only [comapEqValuation, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        split_ifs <;> simp }

theorem hcaseExfalsoEq_2 (b : Fin (M + 1)) (w : Fin (M + 1) → K) (v : Space (M + 1)) :
    basisMonomialsConstr b w v = comapEqValuation b w v :=
  rfl

open Classical in
def inlMemCone (b : Fin (M + 1)) (w : Fin (M + 1) → K) : Fin (M + 1) → K :=
  fun j => if w (Equiv.swap 0 b j) = 0 then 1 else w (Equiv.swap 0 b j)

variable {b : Fin (M + 1)} {w : Fin (M + 1) → K}

theorem oneIdentity_318 (hb : w b = 1) : inlMemCone b w 0 = 1 := by
  simp [inlMemCone, hb]

theorem valueNeZero_297 (j : Fin (M + 1)) : inlMemCone b w j ≠ 0 := by
  unfold inlMemCone
  split_ifs with h
  exacts [one_ne_zero, h]

theorem wIdentity_46 : comapEqValuation b w (inlMemCone b w) = w := by
  funext i
  by_cases hi : w i = 0 <;> simp [comapEqValuation, inlMemCone, hi]

theorem existsEquivSwap (hb : w b = 1) (j : Fin (M + 1)) : ∃ i, inlMemCone b w j = w i := by
  by_cases h : w (Equiv.swap 0 b j) = 0
  · exact ⟨b, by simp [inlMemCone, h, hb]⟩
  · exact ⟨Equiv.swap 0 b j, by simp [inlMemCone, h]⟩

theorem hcaseExfalsoEq (hb : w b = 1) {j : Fin (M + 1)} (hj : w (Equiv.swap 0 b j) = 0) :
    inlMemCone b w j = inlMemCone b w 0 := by
  simp [inlMemCone, hj, hb]

theorem vEqZero_38 (hb : w b ≠ 0) {v : Space (M + 1)} (hvImpl : ∀ j, w (Equiv.swap 0 b j) = 0 → v j = v 0)
    (h0 : comapEqValuation b w v = 0) : v = 0 := by
  have key : ∀ j, w (Equiv.swap 0 b j) ≠ 0 → v j = 0 := fun j hj => by
    have := congrFun h0 (Equiv.swap 0 b j)
    simpa [comapEqValuation, hj] using this
  have h00Impl : v 0 = 0 := key 0 (by simpa using hb)
  funext j
  by_cases hj : w (Equiv.swap 0 b j) = 0
  · rw [hvImpl j hj, h00Impl]
    rfl
  · exact key j hj

open Classical in
def natDegreeIdentity {k : Type} [CommRing k] (b : Fin (M + 1)) (w : Fin (M + 1) → K) (c : k)
    (P : MvPolynomial (Option (Fin (M + 1))) ℤ) : MvPolynomial (Fin (M + 1)) k :=
  aeval (fun o : Option (Fin (M + 1)) => o.elim (C c) fun i => if w i = 0 then 0 else X (Equiv.swap 0 b i)) P

theorem isHomogeneousInProof_47 {k : Type} [CommRing k] (b : Fin (M + 1)) (w : Fin (M + 1) → K) (c : k) {a : ℕ}
    {P : MvPolynomial (Option (Fin (M + 1))) ℤ}
    (hP : P.IsWeightedHomogeneous (fun o : Option (Fin (M + 1)) => o.elim 0 fun _ => 1) a) :
    (natDegreeIdentity b w c P).IsHomogeneous a :=
  ProjectiveHeights.aevalIsHomogeneous_2 hP fun o => by
    cases o with
    | none => exact isHomogeneous_C _ _
    | some i =>
      simp only [Option.elim]
      split_ifs
      exacts [isHomogeneous_zero _ _ _, isHomogeneous_X _ _]

theorem aevalEqPow {k A : Type} [CommRing k] [CommRing A] [Algebra k A] (b : Fin (M + 1))
    (w : Fin (M + 1) → K) (c : k) (P : MvPolynomial (Option (Fin (M + 1))) ℤ) (v : Fin (M + 1) → A) :
    aeval v (natDegreeIdentity b w c P) = value (algebraMap k A c) (comapEqValuation b w v) P := by
  rw [natDegreeIdentity, value, ← AlgHom.coe_restrictScalars' (R := ℤ) (aeval v), ← AlgHom.comp_apply, comp_aeval]
  refine congrArg (fun f => aeval f P) (funext fun o => ?_)
  cases o with
  | none => simp
  | some i => by_cases hi : w i = 0 <;> simp [comapEqValuation, hi]


def gen (M g : ℕ) (b : Fin (M + 1)) : Option (Fin (M + 1)) → Fin (neIffLeSelfPow.dim M g + 1) :=
  fun o => o.elim (neIffLeSelfPow.comapDistinct M g b (b, 1)) fun i => neIffLeSelfPow.comapDistinct M g b (i, 0)

theorem aevalEqValue_5 {R : Type} [CommRing R] (M g : ℕ) (b : Fin (M + 1))
    (z : Fin (neIffLeSelfPow.dim M g + 1) → R) (P : MvPolynomial (Option (Fin (M + 1))) ℤ) :
    aeval z (rename (gen M g b) P) =
      value (z (neIffLeSelfPow.comapDistinct M g b (b, 1))) (fun i => z (neIffLeSelfPow.comapDistinct M g b (i, 0))) P := by
  rw [aeval_rename, value]
  refine congrArg (fun f => aeval f P) (funext fun o => ?_)
  cases o <;> rfl

theorem boundedDegreeRename_12 (M g : ℕ) (b : Fin (M + 1)) {h : ℕ} {P : MvPolynomial (Option (Fin (M + 1))) ℤ}
    (hP : Bounded h P) : Bounded h (rename (gen M g b) P) :=
  ⟨(totalDegree_rename_le _ _).trans hP.1, (neIffLeSelfPow.renameBound_2 _ _).trans hP.2⟩

theorem aevalEqValue_6 {F : Type} [Field F] (M g : ℕ) {b : Fin (M + 1)} (θ : F) {y : Fin (M + 1) → F}
    (hb : y b ≠ 0) (P : MvPolynomial (Option (Fin (M + 1))) ℤ) :
    aeval (neIffLeSelfPow.lift M g b θ y) (rename (gen M g b) P) = value θ ((y b)⁻¹ • y) P := by
  rw [aevalEqValue_5]
  congr 1
  · rw [neIffLeSelfPow.liftEqPow]
    simp [hb]
  · funext i
    rw [neIffLeSelfPow.liftEqPow]
    simp

theorem logOffBoundary {k : Type} [Field k] [Algebra k K] {g r e N : ℕ} (b : Fin (M + 1))
    {B : Fin r → MvPolynomial (Option (Fin (M + 1))) ℤ} (hB : ∀ j, IsForm g e (B j))
    {z : Fin (neIffLeSelfPow.dim M g + 1) → K} {t : K} {w : Fin (M + 1) → K}
    (hz : ∀ i l, z (neIffLeSelfPow.comapDistinct M g b (i, l)) = t ^ (l : ℕ) * w i)
    {gBImpl : Fin r → MvPolynomial (Fin N) k} {x : Fin N → K} (hgx : ∀ j, aeval x (gBImpl j) = value t w (B j))
    (hxz : ∀ c, ∃ i, x c = w i) {O : ValuationSubring K} {bbImpl : Fin (neIffLeSelfPow.dim M g + 1)}
    (hO : ∀ i, z i / z bbImpl ∈ O)
    (hoff : ∃ j, O.valuation (aeval (fun i => z i / z bbImpl)
      (neIffLeSelfPow.algebraicIndependentEqZero M g b (finProdFinEquiv.symm j).2 (B (finProdFinEquiv.symm j).1))) = 1) :
    Log.OffBoundary gBImpl e x O := by
  intro b' hb' _
  obtain ⟨j, hj⟩ := hoff
  obtain ⟨i1Impl, hi1⟩ := hxz b'
  refine ⟨(finProdFinEquiv.symm j).1, ?_⟩
  rw [hi1] at hb' ⊢
  rw [hgx]
  have hw : ∀ i, z (neIffLeSelfPow.comapDistinct M g b (i, 0)) = w i := fun i => by simpa using hz i 0
  set c := (finProdFinEquiv.symm j).2
  set j' := (finProdFinEquiv.symm j).1
  have hdegImpl : (B j').totalDegree ≤ g + 1 := by have := (hB j').2.1; omega
  have e1 : (fun i => z i / z bbImpl) = fun i => (z bbImpl)⁻¹ ^ (1 : Fin (neIffLeSelfPow.dim M g + 1) → ℕ) i * z i :=
    funext fun i => by simp [div_eq_inv_mul]
  rw [e1, ProjectiveHeights.aevalIdentity_176 (neIffLeSelfPow.isHomogeneousInProof_50 M g b c (B j') (hB j').1),
    neIffLeSelfPow.aevalEqValue_3 M g b c (B j') hdegImpl z t w hz] at hj
  have key : (z bbImpl)⁻¹ ^ (e + 1) * (w c * value t w (B j')) =
      w c / z bbImpl * ((w i1Impl / z bbImpl) ^ e * (value t w (B j') / w i1Impl ^ e)) := by
    have h1 : w i1Impl ^ e * (w i1Impl ^ e)⁻¹ = 1 := mul_inv_cancel₀ (pow_ne_zero _ hb')
    calc (z bbImpl)⁻¹ ^ (e + 1) * (w c * value t w (B j'))
        = (z bbImpl)⁻¹ ^ (e + 1) * (w c * value t w (B j')) * (w i1Impl ^ e * (w i1Impl ^ e)⁻¹) := by rw [h1, mul_one]
      _ = _ := by ring
  rw [key, map_mul, map_mul, map_pow] at hj
  have hp : O.valuation (w c / z bbImpl) ≤ 1 := (O.valuation_le_one_iff _).mpr (by rw [← hw]; exact hO _)
  have hq : O.valuation (w i1Impl / z bbImpl) ^ e ≤ 1 :=
    pow_le_one' ((O.valuation_le_one_iff (w i1Impl / z bbImpl)).mpr (by rw [← hw]; exact hO _)) e
  calc (1 : O.ValueGroup) = _ := hj.symm
    _ ≤ 1 * (1 * O.valuation (value t w (B j') / w i1Impl ^ e)) := mul_le_mul' hp (mul_le_mul' hq le_rfl)
    _ = _ := by rw [one_mul, one_mul]

theorem addGtFinProdFinEquiv_2 {F : Type} [Field F] [NumberField F] (logInProof_179 : Log.ModelMvPolynomialCondition) (containsSpecialLinearLog : MvPolynomialNumberFieldCondition_4)
    {g r s e a' t : ℕ} {E : Fin s → MvPolynomial (Option (Fin (M + 1))) ℤ} {a : Fin s → ℕ}
    {B : Fin r → MvPolynomial (Option (Fin (M + 1))) ℤ} {h : MvPolynomial (Option (Fin (M + 1))) ℤ}
    (hE : ∀ i, IsForm g (a i) (E i)) (hB : ∀ j, IsForm g e (B j)) (hh : IsForm t a' h)
    (σ : F →+* ℂ) (θ : F) (hθ : Exceptional g ![θ])
    (housePhase : HyperbolicModulo (cone (σ θ) E B) {x | value (σ θ) x h = 0}) {y : Fin (M + 1) → F}
    (isAlgebraicInProof_148 : ∀ i, value θ y (E i) = 0) (hyBImpl : ∃ j, value θ y (B j) ≠ 0) (hyh : value θ y h ≠ 0)
    {b : Fin (M + 1)} (hb : y b ≠ 0) {g' : ℕ} (hg' : g + 2 ≤ g') (X : Site (neIffLeSelfPow.dim M g))
    (hValuePos_32 : 0 < X.n) (hspImpl : Specialises X.x (neIffLeSelfPow.lift M g b θ y))
    (hrel : ∀ ρ, Bounded g' ρ → aeval (neIffLeSelfPow.lift M g b θ y) ρ = 0 → aeval X.x ρ = 0) :
    AlgebraicIndependentSuccCondition X fun j : Fin (r * (M + 1)) =>
      neIffLeSelfPow.algebraicIndependentEqZero M g b (finProdFinEquiv.symm j).2 (B (finProdFinEquiv.symm j).1) := by
  have hbdImpl : ∀ {h : ℕ} {ρ : MvPolynomial (Fin (neIffLeSelfPow.dim M g + 1)) ℤ}, h ≤ g' → Bounded h ρ →
      Bounded g' ρ :=
    fun hh hρ => ⟨hρ.1.trans hh, hρ.2.trans (Nat.pow_le_pow_right (by norm_num) hh)⟩
  have hw : ∀ i l, neIffLeSelfPow.lift M g b θ y (neIffLeSelfPow.comapDistinct M g b (i, l)) = θ ^ (l : ℕ) * ((y b)⁻¹ • y) i :=
    neIffLeSelfPow.liftEqPow M g b θ y
  have hwb : ((y b)⁻¹ • y) b = 1 := by simp [hb]
  set t' := X.x (neIffLeSelfPow.comapDistinct M g b (b, 1)) with ht'
  have hx0 : X.x (neIffLeSelfPow.comapDistinct M g b (b, 0)) = 1 := by rw [neIffLeSelfPow.comapDistinctEqZero_2]; exact X.one
  have hx : ∀ i l, X.x (neIffLeSelfPow.comapDistinct M g b (i, l)) = t' ^ (l : ℕ) * X.x (neIffLeSelfPow.comapDistinct M g b (i, 0)) := by
    intro i l
    have h := hrel (neIffLeSelfPow.rel M g b i l) (hbdImpl hg' (neIffLeSelfPow.boundedDegreeRel M g b i l)) (by
      simp only [neIffLeSelfPow.rel, map_sub, map_mul, map_pow, aeval_X, hw, hwb]
      simp)
    simp only [neIffLeSelfPow.rel, map_sub, map_mul, map_pow, aeval_X, hx0] at h
    simp only [pow_one, one_pow, mul_one] at h
    rw [sub_eq_zero] at h
    rw [h]
  obtain ⟨H, hH0, boundedDegree_138, hUniqueAlgEquiv_4⟩ := hθ
  have hint : IsIntegral ℚ t' := by
    have h := hrel (rename (fun _ => neIffLeSelfPow.comapDistinct M g b (b, 1)) H)
      (hbdImpl (by omega) ⟨(totalDegree_rename_le _ _).trans boundedDegree_138.1, (neIffLeSelfPow.renameBound_2 _ _).trans boundedDegree_138.2⟩) (by
        have hc : (neIffLeSelfPow.lift M g b θ y ∘ fun _ => neIffLeSelfPow.comapDistinct M g b (b, 1)) = ![θ] := by
          funext o
          fin_cases o
          simp [hw, hwb]
        rw [aeval_rename, hc]
        exact hUniqueAlgEquiv_4)
    rw [aeval_rename] at h
    exact neIffLeSelfPow.isIntegralInProof_63 t' H hH0 h
  have oneLeExpExp : σ θ ∈ (minpoly ℚ t').aroots ℂ := by
    refine neIffLeSelfPow.minpolyMembership_3 t' θ σ hint fun P hP => ?_
    have e1 := Polynomial.aeval_algHom_apply (MvPolynomial.aeval X.x)
      (MvPolynomial.X (neIffLeSelfPow.comapDistinct M g b (b, 1)) : MvPolynomial (Fin (neIffLeSelfPow.dim M g + 1)) ℤ) P
    have e2 := Polynomial.aeval_algHom_apply (MvPolynomial.aeval (neIffLeSelfPow.lift M g b θ y))
      (MvPolynomial.X (neIffLeSelfPow.comapDistinct M g b (b, 1)) : MvPolynomial (Fin (neIffLeSelfPow.dim M g + 1)) ℤ) P
    rw [aeval_X] at e1 e2
    have h := hspImpl _ (by rw [← e1]; exact hP)
    rw [← e2, hw, hwb] at h
    simpa using h
  let σ' : (IntermediateField.adjoin ℚ {t'}) →ₐ[ℚ] ℂ :=
    (IntermediateField.algHomAdjoinIntegralEquiv ℚ hint).symm ⟨σ θ, oneLeExpExp⟩
  have hσ' : σ' (IntermediateField.AdjoinSimple.gen ℚ t') = σ θ :=
    IntermediateField.algHomAdjoinIntegralEquiv_symm_apply_gen ℚ hint _
  have : FiniteDimensional ℚ (IntermediateField.adjoin ℚ {t'}) := IntermediateField.adjoin.finiteDimensional hint
  have : NumberField (IntermediateField.adjoin ℚ {t'}) := ⟨⟩
  let _ : Algebra (IntermediateField.adjoin ℚ {t'}) ℂ := σ'.toRingHom.toAlgebra
  have hcKImpl : algebraMap (IntermediateField.adjoin ℚ {t'}) X.K (IntermediateField.AdjoinSimple.gen ℚ t') = t' :=
    IntermediateField.AdjoinSimple.algebraMap_gen ℚ t'
  have hcCImpl : algebraMap (IntermediateField.adjoin ℚ {t'}) ℂ (IntermediateField.AdjoinSimple.gen ℚ t') = σ θ := hσ'
  have htrImpl : HasTrdeg (IntermediateField.adjoin ℚ {t'}) X.K X.n := by
    have : Algebra.IsAlgebraic ℚ (IntermediateField.adjoin ℚ {t'}) := Algebra.IsAlgebraic.of_finite _ _
    exact ⟨X.x ∘ X.T, (Algebra.IsAlgebraic.isTranscendenceBasis_iff ℚ (IntermediateField.adjoin ℚ {t'})).mp X.basis⟩
  obtain ⟨v0, hv0Impl⟩ : ∃ v0 : Fin (M + 1) → X.K, ∀ i, X.x (neIffLeSelfPow.comapDistinct M g b (i, 0)) = v0 i :=
    ⟨_, fun _ => rfl⟩
  have hz : ∀ i l, X.x (neIffLeSelfPow.comapDistinct M g b (i, l)) = t' ^ (l : ℕ) * v0 i := fun i l => by rw [hx, hv0Impl]
  have hvb : v0 b = 1 := by rw [← hv0Impl, hx0]
  have hvalImpl : ∀ P, aeval X.x (rename (gen M g b) P) = value t' v0 P := fun P => by
    rw [aevalEqValue_5]
    congr 1
    funext i
    exact hv0Impl i
  have hlift : ∀ {c : ℕ} {P : MvPolynomial (Option (Fin (M + 1))) ℤ},
      P.IsWeightedHomogeneous (fun o : Option (Fin (M + 1)) => o.elim 0 fun _ => 1) c →
      aeval (neIffLeSelfPow.lift M g b θ y) (rename (gen M g b) P) = (y b)⁻¹ ^ c * value θ y P :=
    fun hP => by rw [aevalEqValue_6 M g θ hb, ProjectiveHeights.valueIdentity_3 hP]
  have hdescInProof_2 : ∀ i, value t' v0 (E i) = 0 := fun i => by
    rw [← hvalImpl]
    refine hrel _ (hbdImpl (by omega) (boundedDegreeRename_12 M g b (hE i).2)) ?_
    rw [hlift (hE i).1, isAlgebraicInProof_148 i, mul_zero]
  have hNeInProof : ∀ {c : ℕ} {P : MvPolynomial (Option (Fin (M + 1))) ℤ},
      P.IsWeightedHomogeneous (fun o : Option (Fin (M + 1)) => o.elim 0 fun _ => 1) c →
      value θ y P ≠ 0 → value t' v0 P ≠ 0 := fun {c P} hP hP0 h0 => by
    have h1 := hspImpl (rename (gen M g b) P) (by rw [hvalImpl]; exact h0)
    rw [hlift hP] at h1
    exact hP0 ((mul_eq_zero.mp h1).resolve_left (pow_ne_zero _ (inv_ne_zero hb)))
  have hadj : IntermediateField.adjoin (IntermediateField.adjoin ℚ {t'}) (Set.range (inlMemCone b v0)) = ⊤ := by
    refine eq_top_iff.mpr fun z _ => ?_
    have hz' : z ∈ IntermediateField.adjoin ℚ (Set.range X.x) := by rw [X.top]; trivial
    refine (IntermediateField.mem_restrictScalars _).mp (IntermediateField.adjoin_le_iff.mpr ?_ hz')
    rintro _ ⟨m, rfl⟩
    obtain ⟨⟨i, l⟩, rfl⟩ := (neIffLeSelfPow.comapDistinct M g b).surjective m
    rw [SetLike.mem_coe, IntermediateField.mem_restrictScalars, hz]
    refine mul_mem (pow_mem ?_ _) ?_
    · rw [← hcKImpl]
      exact IntermediateField.algebraMap_mem _ _
    · by_cases hi : v0 i = 0
      · rw [hi]
        exact zero_mem _
      · refine IntermediateField.subset_adjoin _ _ ⟨Equiv.swap 0 b i, ?_⟩
        simp [inlMemCone, hi]
  let Y : Model (IntermediateField.adjoin ℚ {t'}) X.K := ⟨M, inlMemCone b v0, oneIdentity_318 hvb, valueNeZero_297, hadj⟩
  have hform : ∀ P, aeval (inlMemCone b v0) (natDegreeIdentity b v0 (IntermediateField.AdjoinSimple.gen ℚ t') P) = value t' v0 P :=
    fun P => by
    rw [aevalEqPow, hcKImpl, wIdentity_46]
  have hSpaceInProof_4 : ∀ P (u : Space (M + 1)),
      aeval u (natDegreeIdentity b v0 (IntermediateField.AdjoinSimple.gen ℚ t') P) = value (σ θ) (basisMonomialsConstr b v0 u) P :=
    fun P u => by rw [aevalEqPow, hcCImpl, hcaseExfalsoEq_2]
  have hlinImpl : ∀ u : Space (M + 1), BombieriLang.AdditiveToMulCondition Y u → ∀ j, v0 (Equiv.swap 0 b j) = 0 → u j = u 0 := by
    intro u hu j hj
    have h1 := hu.2
      (MvPolynomial.X j - MvPolynomial.X 0 : MvPolynomial (Fin (M + 1)) (IntermediateField.adjoin ℚ {t'})) 1
      ((isHomogeneous_X _ _).sub (isHomogeneous_X _ _)) (by
        simp only [map_sub, aeval_X]
        exact sub_eq_zero.mpr (hcaseExfalsoEq hvb hj))
    simpa [sub_eq_zero] using h1
  have hb1 : v0 b ≠ 0 := by rw [hvb]; exact one_ne_zero
  have hSpaceInProof_2 : HyperbolicModulo {u : Space (Y.M + 1) | BombieriLang.AdditiveToMulCondition Y u ∧
      ∃ l, aeval u (natDegreeIdentity b v0 (IntermediateField.AdjoinSimple.gen ℚ t') (B l)) ≠ 0}
      {u | aeval u (natDegreeIdentity b v0 (IntermediateField.AdjoinSimple.gen ℚ t') h) = 0} := by
    refine impInl_2 (basisMonomialsConstr b v0) housePhase ?_ ?_ ?_
    · rintro u ⟨hu, l, hl⟩
      refine ⟨fun h0 => hu.1 (vEqZero_38 hb1 (hlinImpl u hu) h0), fun i => ?_, l, ?_⟩
      · rw [← hSpaceInProof_4]
        exact hu.2 _ _ (isHomogeneousInProof_47 b v0 _ (hE i).1) ((hform _).trans (hdescInProof_2 i))
      · rwa [← hSpaceInProof_4]
    · rintro u - hu
      show aeval u _ = 0
      rw [hSpaceInProof_4]
      exact hu
    · rintro p ⟨hp, -⟩ q ⟨hq, -⟩ c hc
      have h0 := vEqZero_38 (v := q - c • p) hb1
        (fun j hj => by simp only [Pi.sub_apply, Pi.smul_apply, hlinImpl q hq j hj, hlinImpl p hp j hj])
        (by rw [← hcaseExfalsoEq_2, map_sub, map_smul, hc, sub_self])
      exact sub_eq_zero.mp h0
  have differentiableOnEqExp := logInProof_179 (IntermediateField.adjoin ℚ {t'}) X.K Y X.n r e a'
    (fun l => natDegreeIdentity b v0 (IntermediateField.AdjoinSimple.gen ℚ t') (B l))
    (natDegreeIdentity b v0 (IntermediateField.AdjoinSimple.gen ℚ t') h) hValuePos_32 htrImpl
    (fun l => isHomogeneousInProof_47 b v0 _ (hB l).1)
    (by
      obtain ⟨j, hj⟩ := hyBImpl
      exact ⟨j, fun h0 => hNeInProof (hB j).1 hj ((hform (B j)).symm.trans h0)⟩)
    (isHomogeneousInProof_47 b v0 _ hh.1) (fun h0 => hNeInProof hh.1 hyh ((hform h).symm.trans h0)) hSpaceInProof_2
  exact containsSpecialLinearLog (neIffLeSelfPow.dim M g) (r * (M + 1)) (M + 1) r e X _ (IntermediateField.adjoin ℚ {t'})
    (fun l => natDegreeIdentity b v0 (IntermediateField.AdjoinSimple.gen ℚ t') (B l))
    (inlMemCone b v0) hValuePos_32 differentiableOnEqExp fun O bbImpl hfinComp onePointInfty_2 => logOffBoundary b hB hz (fun j => hform (B j)) (existsEquivSwap hvb)
      hfinComp.2.2 onePointInfty_2

end hcaseExfalso

open hcaseExfalso in
theorem hcaseExfalso : LogLiftCondition := by
  intro _ logInProof_179 containsSpecialLinearLog G G' liftInProof_39 hPW g M r s e a' t E a B h hMr hE hB hh F _ _ σ θ hθ housePhase y hy hyh
  obtain ⟨hy0, isAlgebraicInProof_148, hyBImpl⟩ := hy
  obtain ⟨b, hb0Impl⟩ := Function.ne_iff.mp hy0
  have hb : y b ≠ 0 := hb0Impl
  have hg2 : g + 2 ≤ (g + 2) ^ (g + 3) := Nat.le_self_pow (by omega) _
  have dataLam : Data ((g + 2) ^ (g + 3))
      (fun j : Fin (r * (M + 1)) => neIffLeSelfPow.algebraicIndependentEqZero M g b (finProdFinEquiv.symm j).2
        (B (finProdFinEquiv.symm j).1)) (fun _ => e + 1) ![] := by
    refine ⟨neIffLeSelfPow.cardLePow g M r hMr, fun j => ⟨neIffLeSelfPow.isHomogeneousInProof_50 _ _ _ _ _
      (hB _).1, ?_, ?_⟩, fun i => Fin.elim0 i⟩
    · exact (neIffLeSelfPow.totalDegreeBound_35 _ _ _ _ _).trans
        (by have := (hB (finProdFinEquiv.symm j).1).2.1; omega)
    · exact (neIffLeSelfPow.someApplyLe _ _ _ _ _).trans ((hB _).2.2.trans
        (Nat.pow_le_pow_right (by norm_num) (by omega)))
  have hValuationDistinct : neIffLeSelfPow.lift M g b (θ : F) y 0 = 1 := by
    rw [← neIffLeSelfPow.comapDistinctEqZero_2 M g b, neIffLeSelfPow.liftEqPow]; simp [hb]
  have hAevalLift : ∃ j, aeval (neIffLeSelfPow.lift M g b (θ : F) y)
      (neIffLeSelfPow.algebraicIndependentEqZero M g b (finProdFinEquiv.symm j).2 (B (finProdFinEquiv.symm j).1)) ≠ 0 := by
    obtain ⟨j0Impl, hj0⟩ := hyBImpl
    refine ⟨finProdFinEquiv (j0Impl, b), ?_⟩
    simp only [Equiv.symm_apply_apply]
    rw [neIffLeSelfPow.aevalEqValue_4 M g b b (θ : F) y (B j0Impl) (hB j0Impl)]
    simp [hb, hj0]
  rcases hPW ((g + 2) ^ (g + 3)) (neIffLeSelfPow.dim M g) (r * (M + 1)) _ _ dataLam F
      (neIffLeSelfPow.lift M g b (θ : F) y) hValuationDistinct hAevalLift with key | ⟨X, hValuePos_32, -, hspImpl, hrel, hnot⟩
  swap
  · exact absurd (addGtFinProdFinEquiv_2 logInProof_179 containsSpecialLinearLog hE hB hh σ (θ : F) hθ housePhase isAlgebraicInProof_148 hyBImpl hyh hb hg2 X hValuePos_32 hspImpl hrel) hnot
  have hd : 1 ≤ finrank ℚ F := Module.finrank_pos
  have hG := neIffLeSelfPow.sqrtLeExp G G' liftInProof_39 g (finrank ℚ F) hd
  have hG0Impl : G ((g + 2) ^ (g + 3)) ≤ G' g := by
    obtain ⟨⟨hmono, hgood⟩, hitImpl⟩ := liftInProof_39
    have hidImpl : ∀ x, x ≤ G x := fun x =>
      le_trans (le_trans (by omega) (Nat.le_self_pow (by omega) (x + 2))) (hgood x)
    have h1 : (g + 2) ^ (g + 3) ≤ G (G g) := by
      calc (g + 2) ^ (g + 3) ≤ (g + 1 + 2) ^ (g + 1 + 2) := by
            rw [show g + 1 + 2 = g + 3 by omega]
            exact Nat.pow_le_pow_left (by omega) _
        _ ≤ G (g + 1) := hgood (g + 1)
        _ ≤ G (G g) := hmono (le_trans (by omega) (Nat.le_self_pow (by omega) (g + 2)) |>.trans (hgood g))
    have hmonImpl := hmono.monotone_iterate_of_le_map (hidImpl g)
    calc G ((g + 2) ^ (g + 3)) ≤ G (G (G g)) := hmono h1
      _ = G^[3] g := rfl
      _ ≤ G^[99] g := hmonImpl (by norm_num)
      _ ≤ G' g := hitImpl g
  have hc := neIffLeSelfPow.finsuppLeCard g θ B (fun _ => e) hB y b hb hyBImpl
  have hCountNonneg : 0 ≤ count (fun j : Fin (r * (M + 1)) => neIffLeSelfPow.algebraicIndependentEqZero M g b
      (finProdFinEquiv.symm j).2 (B (finProdFinEquiv.symm j).1))
      (fun _ => e + 1) (neIffLeSelfPow.lift M g b (θ : F) y) :=
    finsum_nonneg fun v => finsum_nonneg fun _ => Real.log_natCast_nonneg _
  have hdisc : 0 ≤ Real.log |(discr F : ℝ)| := by
    refine Real.log_nonneg ?_
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs (NumberField.discr_ne_zero F)
  calc logHeight y ≤ logHeight (neIffLeSelfPow.lift M g b (θ : F) y) :=
        neIffLeSelfPow.logHeightBound_56 M g b (θ : F) y hb
    _ ≤ _ := key
    _ ≤ _ := add_le_add (mul_le_mul (by exact_mod_cast hG0Impl) hc hCountNonneg (by positivity))
        (mul_le_mul_of_nonneg_right (by exact_mod_cast hG) (by linarith))

end Arithmetic.LogarithmicHeights
