import P.TranscendenceValuations.CurveOrbitPoints.CenterInvariant2
import P.TranscendenceValuations.CurveOrbitPoints.Forms
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

namespace ProjectiveDynamics.submoduleBinaryPolynomial
open MvPolynomial IntermediateField FunctionFieldHeights Matrix ProjectiveDynamics.CurveOrbitUltraproduct
open ProjectiveDynamics.W (aevalEquivEqMinpoly mapBindMvPolynomialEq subalgebraCondition_2 evalIdentity_51 aevalIdentity_51 toAffinePoint algebraMapIdentity_11)
open ValuationHeightToolkit (colLeSpan)
noncomputable section
variable {κ K W : Type} [Field κ] [IsAlgClosed κ] [CharZero κ] [Field K] [IsAlgClosed K] [CharZero K] [Field W]
  [IsAlgClosed W] [CharZero W] [Algebra κ K] [Algebra K W] [Algebra κ W] [IsScalarTower κ K W]
  {f g : EncPrimrecCondition κ 2} {b m : ℕ} {ι : Fin 3 → addSubmonoidInProof K 1} {q : addSubmonoidInProof K 2} {t : Fin 2 → W} {x x' : Fin 3 → W}

theorem subgroupEquiv_2 (h : AlgebraicIndependent κ x) (h' : AlgebraicIndependent κ x') : ∃ τ : W ≃ₐ[κ] W, τ ∘ x = x' :=
  ValuationHeightToolkit.D.subgroupEquiv_2 (by rw [colLeSpan, colLeSpan, (RingHom.injective_iff_ker_eq_bot _).1 h, (RingHom.injective_iff_ker_eq_bot _).1 h'])
theorem bijectiveIdentity (w : SubmoduleMatrixAlgebraicCondition) (d2 : 2 ≤ f.d) (h : AlgebraicIndependent κ x) {Q : addSubmonoidInProof W 2} (m : SubalgebraCondition f b Q) (e : eval x Q = 0) :
    ∃ l, 0 < l ∧ (∃ x₀, AlgebraicIndependent κ x₀ ∧ (f.pow l).eNNRealIdentity x₀ = x) ∧ ∀ x', AlgebraicIndependent κ x' →
      (f.pow l).eNNRealIdentity x' = x → ∃ θ : W →ₐ[κ] W, Function.Bijective θ ∧ θ ∘ x = x' ∧ aevalEquivEqMinpoly θ Q ∣ up W (f.pow l) Q := by
  obtain ⟨φ, hφ⟩ := subgroupEquiv_2 (x' := f.eNNRealIdentity x) h (algebraicIndependent_iff.2 fun A z =>
    (map_eq_zero_iff _ f.injectivePull).1 (h.eq_zero_of_aeval_eq_zero _ ((f.aevalIdentity_22 x A).trans z)))
  obtain ⟨l, analyticAtInProof, hl⟩ := (w κ W f d2 b x h).2 φ (congrFun hφ) φ.bijective
  have a : ∀ l, ⇑((φ : W →ₐ[κ] W) ^ l) ∘ x = (f.pow l).eNNRealIdentity x := fun l => by
    induction l with
    | zero => exact (f.powIdentity_22 0 x).symm
    | succ l ih => rw [pow_succ, EncPrimrecCondition.addEqPullDPos_2, EncPrimrecCondition.pullDPosIdentity, ← ih, rootCompAevalApplyEq, ← hφ]; rfl
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : W ≃ₐ[κ] W, (Φ : W →ₐ[κ] W) = (φ : W →ₐ[κ] W) ^ l :=
    ⟨.ofBijective ((φ : W →ₐ[κ] W) ^ l) (by rw [AlgHom.coe_pow]; exact φ.bijective.iterate l), rfl⟩
  have a := a l
  rw [← hΦ] at a hl
  refine ⟨l, analyticAtInProof, ⟨(Φ.symm : W →ₐ[κ] W) ∘ x, h.map' Φ.symm.injective,
    by rw [rootCompAevalApplyEq, ← a]; exact funext fun i => Φ.symm_apply_apply _⟩, fun x' h' e' => ?_⟩
  obtain ⟨τ, rfl⟩ := subgroupEquiv_2 h h'
  have r : ⇑((τ.symm.trans Φ.symm : W ≃ₐ[κ] W) : W →ₐ[κ] W) ∘ x = x := funext fun i => Φ.symm_apply_eq.2
    (τ.symm_apply_eq.2 ((congrFun (e'.symm.trans (rootCompAevalApplyEq _ (τ : W →ₐ[κ] W) x)) i).trans (congrArg τ (congrFun a i).symm)))
  have := map_dvd (aevalEquivEqMinpoly (τ : W →ₐ[κ] W)) (hl _ (subalgebraCondition_2 (σ := (τ.symm.trans Φ.symm : W ≃ₐ[κ] W))
    (τ.symm.trans Φ.symm).bijective m) (by rw [← r, evalIdentity_51, e, map_zero])).1
  rw [mapBindMvPolynomialEq, show aevalEquivEqMinpoly (τ : W →ₐ[κ] W) (map ((Φ : W →ₐ[κ] W) : W →+* W) (aevalEquivEqMinpoly ((τ.symm.trans Φ.symm : W ≃ₐ[κ] W) : W →ₐ[κ] W) Q))
    = Q from MvPolynomial.ext _ _ fun α => by simp [coeff_map], MvPolynomial.map_map] at this
  exact ⟨(τ : W →ₐ[κ] W).comp (τ.symm.trans Φ.symm : W ≃ₐ[κ] W), τ.bijective.comp (τ.symm.trans Φ.symm).bijective,
    funext fun i => congrArg τ (congrFun r i), this⟩

variable (κ) in
def E (s : Fin 2 → W) : addSubmonoidInProof W 1 →ₐ[κ] W := (aeval s).restrictScalars κ
theorem fIdentity_14 {A B : Fin 3 → addSubmonoidInProof W 1} (h : ∀ s, E κ s ∘ A = E κ s ∘ B) : A = B :=
  funext fun i => MvPolynomial.funext fun s => congrFun (h s) i
theorem aevalEqEval_46 (A : Fin 2 → addSubmonoidInProof W 1) (s : Fin 2 → W) : (E κ s ∘ fun i => aeval A (ι i)) = mvPolynomialEqAeval ι fun k => eval s (A k) :=
  funext fun i => comp_aeval_apply A ((aeval s).restrictScalars K) (ι i)
theorem formsLtDim (I : IdealValuationSubringCondition) (B : SpanAdjoinCondition) (d2 : 2 ≤ f.d) (p : PrImpl m ι q) (w : submoduleInProof_12 f b ι) (ht : AlgebraicIndependent K t) :
    ∃ n, AevalNormCondition (W := W) (mvPolynomialEqAeval ι) (f.pow n).arithmeticEqMvPolynomial := by
  obtain ⟨n, ζ, hZeroGe_4, h⟩ := mulSingleDistinct (W := W) d2 w 0 one_pos (J := mvPolynomialEqAeval ι) fun s => by rw [pow_one, EncPrimrecCondition.powIdentity_22]; rfl
  obtain ⟨Δ, hAevalGt, hΔ⟩ := inj (W := W) I B p
  have U : ∀ z s : Fin 2 → W, (E κ s ∘ fun i => aeval (fun k => (C (z k) * X k : addSubmonoidInProof W 1)) (ι i)) = mvPolynomialEqAeval ι (z * s) :=
    fun z s => (aevalEqEval_46 _ s).trans (congrArg _ (funext fun k => by simp))
  refine ⟨n, fun s i z => ?_⟩
  rw [← one_mul s, ← U]
  refine detLog _ _ ((U 1 s).trans (.trans (congrArg _ (funext fun k => ?_)) (U (Pi.mulSingle i ζ) s).symm))
    (fIdentity_14 (κ := κ) fun s => by rw [← rootCompAevalApplyEq, ← rootCompAevalApplyEq, U, U, h, one_mul]) fun c => hZeroGe_4 ?_
  · rcases eq_or_ne k i with rfl | c
    exacts [by simp [z], by simp [c]]
  · have := hΔ t (Pi.mulSingle i ζ * t) (mt (ht.eq_zero_of_aeval_eq_zero _) hAevalGt) (by rw [← U, ← c, U, one_mul])
    rw [Pi.mul_apply, Pi.mul_apply, mul_assoc, mul_assoc, mul_comm (t 1),
      mul_left_inj' (mul_ne_zero (ht.ne_zero 0) (ht.ne_zero 1))] at this
    revert this
    exact (Fin.forall_fin_two (p := fun i => (Pi.mulSingle i ζ : Fin 2 → W) 0 = (Pi.mulSingle i ζ : Fin 2 → W) 1 → ζ = 1)).2
      ⟨by simp, by simp [eq_comm]⟩ i
theorem rangeEqIdeal (I : IdealValuationSubringCondition) (B : SpanAdjoinCondition) (wbImpl : SubmoduleMatrixAlgebraicCondition) (d2 : 2 ≤ f.d) (p : PrImpl m ι q) (w : submoduleInProof_12 f b ι)
    (gen : ∀ G : addSubmonoidInProof κ 2, q ∣ map (algebraMap κ K) G → G = 0) (ht : AlgebraicIndependent K t) :
    ∃ (l : ℕ) (Z : Finset (addSubmonoidInProof κ 2)), 0 < l ∧ Z.Nonempty ∧ (∀ G ∈ Z, SubfieldWittVectorCondition G ∧ AevalNormCondition (W := W) (mvPolynomialEqAeval ι) G) ∧
      ∀ y, (∀ G ∈ Z, eval y G = 0) ↔ ∀ G ∈ Z, eval ((f.pow l).eNNRealIdentity y) G = 0 := by
  have hx : AlgebraicIndependent κ (mvPolynomialEqAeval ι t) := algebraicIndependent_iff.2 fun H z => by
    obtain ⟨Z, a, c⟩ := formsImpl (κ := κ) (coneImpl (W := K) (S := Set.univ) p fun _ _ _ => trivial)
    have := ht.eq_zero_of_aeval_eq_zero _ ((comp_aeval_apply ι ((aeval t).restrictScalars κ) H).trans z)
    refine MvPolynomial.funext fun y => (c y (fun G u => ((a G u).1.1 (gen G (((B K m ι q p).1 _ (algebraMapIdentity_11 _ (a G u).1).1).1
      (MvPolynomial.funext fun s => ?_)))).elim) H ?_).trans (map_zero _).symm
    · exact (aeval_bind₁ s _ _).trans ((aeval_map_algebraMap K _ _).trans
        (((a G u).2 _ ⟨s, trivial, rfl⟩).trans (map_zero _).symm))
    · rintro _ ⟨s, -, rfl⟩
      exact (comp_aeval_apply ι (E κ s) H).symm.trans (by rw [this, map_zero])
  have P0 := (B K m ι q p).2.2.2.1 W
  obtain ⟨l, analyticAtInProof, ⟨x₀, h0, e0⟩, hl⟩ := bijectiveIdentity (b := b) wbImpl d2 hx ⟨P0.prime, (natDegreeIdentity P0).1, fun n => by
    obtain ⟨_, ι', q', e, a, p', -, k⟩ := w n
    have := natDegreeIdentity ((B K _ _ _ p').2.2.2.1 W)
    exact ⟨_, this.1, this.2.trans_le a, ((B W _ _ _ P0).1 _ ((toAffinePoint W (f.pow n)).pullEqTotalDegree this.1).1).1
      (MvPolynomial.funext fun s => (aeval_bind₁ s _ _).trans ((congrArg (eval · _) (algebraMapIdentity_96 ι s)).trans
        ((aevalIdentity_51 _ _ _).trans (by rw [ev k, on p', map_zero]))))⟩⟩ (on p t)
  obtain ⟨_, ι', q', e, -, p', a, k⟩ := w l
  have e1 : 0 < e := Nat.pos_of_mul_pos_right ((pow_pos f.d_pos l).trans_le a)
  obtain ⟨u, hu⟩ := pNeNatDegree e1 t
  have grpOverEqSpan := fun x' a c => (hl x' a c).elim fun θ d => d.2.1 ▸ centerInvariant I B d2 p w p' l e1 (ev k) ht hu θ d.1 d.2.2 (d.2.1 ▸ c)
  obtain ⟨Z, z1Impl, z2Impl⟩ := formsImpl (κ := κ) (coneImpl (W := W) (S := {s | ∃ i, s i = 0}) p fun c s a =>
    a.imp fun i z => by rw [Pi.smul_apply, z, smul_zero])
  have vS : ∀ H : addSubmonoidInProof κ 2, (∀ y ∈ mvPolynomialEqAeval ι '' {s : Fin 2 → W | ∃ i, s i = 0}, aeval y H = 0) ↔ AevalNormCondition (W := W) (mvPolynomialEqAeval ι) H := fun H =>
    Set.forall_mem_image.trans ⟨fun h s i z => h ⟨i, z⟩, fun h s z => z.elim (h s)⟩
  simp only [vS] at z1Impl z2Impl
  obtain ⟨n, hn⟩ := formsLtDim I B d2 p w ht
  refine ⟨l, Z, analyticAtInProof, Finset.nonempty_iff_ne_empty.2 fun z => (f.pow n).valueNeZero_18 (MvPolynomial.funext fun y =>
    (z2Impl y (by simp [z]) _ hn).trans (map_zero _).symm), z1Impl, fun y => ⟨fun h G a => ?_, fun h G a => ?_⟩⟩
  · obtain ⟨j, j1Impl, -, hValuationSubringGtPowerSeries⟩ := grpOverEqSpan x₀ h0 e0
    exact ((f.pow l).aevalIdentity_22 y G).symm.trans (z2Impl y h _ ((hValuationSubringGtPowerSeries _).1 fun s i z => by
      rw [EncPrimrecCondition.aevalIdentity_22, j1Impl]; exact (z1Impl G a).2 _ i (by rw [Pi.pow_apply, z, zero_pow e1.ne'])))
  have ξ : ∀ s : Fin 2 → W, (E κ s ∘ fun i => aeval (fun k => (X k ^ e : addSubmonoidInProof W 1)) (ι i)) = mvPolynomialEqAeval ι (s ^ e) :=
    fun s => (aevalEqEval_46 _ s).trans (congrArg _ (funext fun k => by simp))
  refine pNeNatDegree_2 (f.pow l) (E κ u) _ h0 (e0.trans (hu ▸ ξ u).symm) (E κ '' {s | ∃ i, s i = 0}) G (fun x' c c' => ?_) y
    fun G' c => z2Impl _ h G' fun s i z => ?_
  · obtain ⟨j, j1Impl, j2Impl, hValuationSubringGtPowerSeries⟩ := grpOverEqSpan x' c (c'.trans (hu ▸ ξ u))
    exact ⟨j, fIdentity_14 (κ := κ) fun s => (rootCompAevalApplyEq _ _ _).symm.trans ((j1Impl s).trans (ξ s).symm), j2Impl, Set.forall_mem_image.2 fun s z =>
      (comp_aeval_apply _ _ _).trans (z.elim ((hValuationSubringGtPowerSeries G).2 (z1Impl G a).2 s))⟩
  · obtain ⟨r, rfl⟩ := pNeNatDegree e1 s
    rw [← ξ]
    exact (comp_aeval_apply _ _ _).symm.trans (c _ ⟨r, ⟨i, eq_zero_of_pow_eq_zero z⟩, rfl⟩)

theorem pow (I : IdealValuationSubringCondition) : PullCondition_4 := fun _ B wbImpl _ κ K _ _ _ _ _ _ f d2 _ _ b m ι q φ G => by
  haveI : CharZero K := charZero_of_injective_algebraMap (algebraMap κ K).injective
  obtain ⟨W, _, _, _, t, ht⟩ : ∃ (W : Type) (_ : Field W) (_ : IsAlgClosed W) (_ : Algebra K W) (t : Fin 2 → W),
      AlgebraicIndependent K t := ⟨AlgebraicClosure (FractionRing (addSubmonoidInProof K 1)), _, inferInstance, inferInstance, _,
    (algebraicIndependent_X _ K).map' (f := IsScalarTower.toAlgHom K (addSubmonoidInProof K 1) _) 
      ((algebraMap (FractionRing (addSubmonoidInProof K 1)) _).injective.comp (IsFractionRing.injective (addSubmonoidInProof K 1) _))⟩
  haveI : CharZero W := charZero_of_injective_algebraMap (algebraMap K W).injective
  letI := ((algebraMap K W).comp (algebraMap κ K)).toAlgebra
  haveI : IsScalarTower κ K W := .of_algebraMap_eq fun _ => rfl
  by_contra h
  obtain ⟨M, ι₀, M0, p, e, w⟩ := subEqSubmoduleSystem G.chartAtEqFderiv (not_exists.1 h)
  obtain ⟨l, Z, analyticAtInProof, z0, z1Impl, z2Impl⟩ := rangeEqIdeal I B wbImpl d2 p w G.gen ht
  have v : ∀ A ∈ Z, ∀ (s : Fin 2 → K) i, s i = 0 → aeval (mvPolynomialEqAeval (ι 0) (M *ᵥ s)) A = 0 := fun A a s i z => by
    rw [← e, ← map_eq_zero (algebraMap K W), ← aeval_algebraMap_apply]
    exact (congrArg (aeval · A) (funext fun r => (aeval_algebraMap_apply W s (ι₀ r)).symm)).trans
      ((z1Impl A a).2 _ i ((congrArg _ z).trans (map_zero _)))
  obtain ⟨c, hc⟩ := G.one l Z analyticAtInProof z0 (fun A a => (z1Impl A a).1) z2Impl (M *ᵥ ![1, 0]) (M *ᵥ ![0, 1])
    (fun z => one_ne_zero (congrFun (eq_zero_of_mulVec_eq_zero M0 z) 0)) fun A a => ⟨v A a _ 1 rfl, v A a _ 0 rfl⟩
  rw [← mulVec_smul, ← sub_eq_zero, ← mulVec_sub] at hc
  simpa using congrFun (eq_zero_of_mulVec_eq_zero M0 hc) 1

end
end ProjectiveDynamics.submoduleBinaryPolynomial
