module
public import P.AbcPolynomialMethod.WittGroupRepresentations.Submodule

@[expose] public section

noncomputable section
namespace ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {m : ℕ} {N : ℝ} (c : FrameElimCondition)

section
omit [CharP K p]
variable {ι : Type} {dep : ι → ℕ} {ω : ι → ℝ} {γ γ' : ℝ} {Q : idealMvPowerSeries K dep}

private theorem qMemSubmoduleDep_19 (h : Q ∈ submoduleDep p dep K ω γ) (hγ : γ < γ') : Q ∈ submoduleDep_6 p dep K ω γ' :=
  depIffSupport_4.2 fun a ha => (depIffSupport.1 h a ha).trans_lt hγ
private theorem qMemSubmoduleDep_25 (h : Q ∈ submoduleDep_6 p dep K ω γ) (hγ : γ ≤ γ') : Q ∈ submoduleDep_6 p dep K ω γ' :=
  depIffSupport_4.2 fun a ha => (depIffSupport_4.1 h a ha).trans_le hγ
end

omit [CharP K p] in
private theorem submoduleEqSubmoduleDep (z : PrimePowerModules.Pt ℤ) (T : Finset (Fin 7)) (θ : ℝ) :
    mvPolynomialIffAeval p _ K N ((submoduleInProof_6.atom (IhCases.t z T θ)).eval (submoduleInProof_329 p K m N)) =
      submoduleDep_4 _ K (wittVector_2 p K z) (valuationLtOne_2 T) (θ * N) ⊓ submoduleDep_5 p _ K N := depIdentity_12 _

omit [CharP K p] in
private theorem submoduleEqSubmoduleDep_2 (ω : Fin 7 → NNReal) (γ : ℝ) :
    mvPolynomialIffAeval p _ K N ((submoduleInProof_6.atom (IhCases.c ω γ)).eval (submoduleInProof_329 p K m N)) =
      submoduleDep_6 p _ K (fun l => (ω l : ℝ)) (γ * N) ⊓ submoduleDep_5 p _ K N := depIdentity_12 _

private theorem evalIdentity_428 {α L : Type} [Lattice L] (f : α → L) (x y : submoduleInProof_6 α) :
    (x ⊔ y).eval f = x.eval f ⊔ y.eval f ∧ (x ⊓ y).eval f = x.eval f ⊓ y.eval f := ⟨rfl, rfl⟩

theorem evalEqSubmoduleDep_2 {γ : ℝ} :
    mvPolynomialIffAeval p _ K N ((FrameElimCondition.o γ).eval (submoduleInProof_329 p K m N)) = submoduleDep_7 p _ K (valuationLtOne_2 {6}) (γ * N) ⊓ submoduleDep_5 p _ K N := by
  rw [FrameElimCondition.o, submoduleEqSubmoduleDep, valueEqZero_664, depIdentity_9]

theorem submoduleLeEval_2 (v : Fin 3) (e : ℕ) :
    submoduleInProof_314 p K m v e (5 * c.θ * N) ⊓ submoduleDep_5 p _ K N ≤ mvPolynomialIffAeval p _ K N ((c.a v e).eval (submoduleInProof_329 p K m N)) := by
  rintro Q ⟨h1, h2⟩
  simp only [submoduleInProof_314, SetLike.mem_coe, Submodule.mem_iInf] at h1
  rw [FrameElimCondition.a, submoduleIffEval_3]
  refine ⟨by rw [submoduleEqSubmoduleDep]; exact ⟨h1 0, h2⟩, fun x hx => ?_⟩
  obtain ⟨z, -, rfl⟩ := List.mem_map.1 hx
  rw [submoduleEqSubmoduleDep]; exact ⟨h1 z, h2⟩

theorem submoduleLeEval (v : Fin 3) :
    submoduleInProof_210 p K m v (3 * (c.θ * N)) ⊓ submoduleDep_5 p _ K N ≤ mvPolynomialIffAeval p _ K N ((c.d v).eval (submoduleInProof_329 p K m N)) := by
  rintro Q ⟨h1, h2⟩
  simp only [submoduleInProof_210, SetLike.mem_coe, Submodule.mem_iInf] at h1
  rw [FrameElimCondition.d, submoduleIffEval_3]
  refine ⟨by rw [submoduleEqSubmoduleDep, mul_assoc]; exact ⟨h1 0, h2⟩, fun x hx => ?_⟩
  obtain ⟨z, -, rfl⟩ := List.mem_map.1 hx
  rw [submoduleEqSubmoduleDep, mul_assoc]; exact ⟨h1 z, h2⟩

theorem supIdentityMemEval {l T s ρ : ℝ} (hθ : 0 ≤ c.θ * N) (ha : c.hZeroGe ≤ 1) (hb : c.signType_3 ≤ 1)
    (hT : 0 ≤ T * (l + s))
    (hg : ∀ e : ℕ, 1 ≤ e → e ≤ c.r₀ ^ 2 →
      (c.g e + 4 * c.θ) * N + 5 * c.θ * N + (e + m + 1) * (5 * c.θ * N) + 1 ≤
      T * ((e - 1) * l - s * e))
    (hγ : (c.hZeroGe + c.signType_3) * (T * (l + s)) + 4 * (c.θ * N) < c.γ₁ * N)
    (hN : ((c.r₀ ^ 2 : ℕ) + 1) * (2 * (T * (l + s))) + ρ < N)
    {P : idealMvPowerSeries K (depInProof 2 (m + 1))} (hP : P ∈ submoduleInProof_14 p K m (c.r₀ ^ 2) l T s) {R : idealMvPowerSeries K (depInProof_17 (m + 1))}
    (h1 : R ∈ submoduleDep p _ K 1 ρ) (h2 : R ∈ submoduleDep_6 p _ K (valuationLtOne_2 {4, 5, 6}) (c.θ * N))
    (h3 : R ∈ submoduleDep p _ K (valuationLtOne_2 {0, 1}) (4 * (c.θ * N))) :
    supIdentity p K m P * R ∈ mvPolynomialIffAeval p _ K N (c.k₁.eval (submoduleInProof_329 p K m N)) := by
  have hP1 := (pMemSubmodule.1 hP).1
  have hr : 0 ≤ ((c.r₀ ^ 2 : ℕ) : ℝ) * (T * (l + s)) := mul_nonneg (Nat.cast_nonneg _) hT
  have hOT : supIdentity p K m P * R ∈ submoduleDep_5 p _ K N := qMemSubmoduleDep_19 (mulMemDep (supIdentity_7 (ω := 1)
    (by convert submoduleLeAdd hP using 2; ext i; fin_cases i <;> rfl)) h1) (by nlinarith)
  have hW : supIdentity p K m P ∈ submoduleDep p _ K (fun l => (c.w₁ l : ℝ)) ((c.hZeroGe + c.signType_3) * (T * (l + s))) := by
    refine supIdentity_7 (depIffSupport.2 fun a ha => ?_)
    have h0 := depIffSupport.1 (hP1 0) a ha; have h1Impl := depIffSupport.1 (hP1 1) a ha
    rw [addIdentity_385]
    simp only [FrameElimCondition.w₁, Matrix.cons_val_zero, Matrix.cons_val_one]
    nlinarith [NNReal.coe_nonneg c.hZeroGe, NNReal.coe_nonneg c.signType_3]
  have schemeInProof_21 : R ∈ submoduleDep p _ K (fun l => (c.w₁ l : ℝ)) (4 * (c.θ * N)) := depIffSupport.2 fun a ha =>
    (supportIdentitySumLeSumLe (fun l => by fin_cases l <;> simp [FrameElimCondition.w₁, valuationLtOne_2] <;> assumption_mod_cast) a).trans
      (depIffSupport.1 h3 a ha)
  rw [FrameElimCondition.k₁, submoduleIffEval_3, (evalIdentity_428 _ _ _).1, depIdentity_34]
  refine ⟨⟨?_, ?_⟩, fun x hx => ?_⟩
  · rw [FrameElimCondition.h, submoduleEqSubmoduleDep_2, expIdentityIdentity_8]; exact Submodule.mem_inf.2 ⟨by
      simpa only [zero_add] using (mulMemDep_9 (supIdentity_7 (ω := valuationLtOne_2 {4, 5, 6})
      (γ := 0) (depIffSupport.2 fun a _ => by rw [addIdentity_385]; simp [valuationLtOne_2])) h2), hOT⟩
  · rw [submoduleEqSubmoduleDep_2]; exact ⟨qMemSubmoduleDep_19 (mulMemDep hW schemeInProof_21) hγ, hOT⟩
  obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hx
  rw [Finset.mem_toList, FrameElimCondition.types, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hq
  obtain ⟨⟨-, he1, he2Impl⟩, -⟩ := hq
  have he : (q.2 : ℝ) ≤ ((c.r₀ ^ 2 : ℕ) : ℝ) := by exact_mod_cast he2Impl
  rw [(evalIdentity_428 _ _ _).2, depIdentity_53]
  exact SetLike.le_def.1 (sup_le_sup (submoduleLeEval_2 c q.1 q.2) evalEqSubmoduleDep_2.ge) (supIdentityMemSubmodule he1
    ((pMemSubmodule.1 hP).2 q.1 q.2 he1 he2Impl) (submoduleLeAdd hP) h1 (by linarith) (hg q.2 he1 he2Impl)
    (by nlinarith [mul_le_mul_of_nonneg_right he (by linarith : (0 : ℝ) ≤ 2 * (T * (l + s)))]))

theorem mulMemEval {l T s : ℝ} {h : MvPolynomial (Fin 2) K} {δ G G' : ℕ}
    (h0 : h ≠ 0) (hh : h.IsHomogeneous δ)
    (hδ : δ ≤ G') (hG : δ + G ≤ 2 * G') (hc : grpOver p _ K h ∈ submoduleInProof_123 p K m (c.r₀ ^ 2) l T s δ)
    (hθ : 0 ≤ c.θ * N) (ha : c.hZeroGe ≤ 3 / 5) (hb : c.signType_3 ≤ 3 / 5) (hT : 0 ≤ T * (l + s))
    (hg : ∀ e : ℕ, 1 ≤ e → e ≤ c.r₀ ^ 2 →
      (c.g e + 4 * c.θ) * N + 5 * c.θ * N + (e + m + 1) * (5 * c.θ * N) + 1 ≤
      T * ((e - 1) * l - s * e))
    (hγ : (c.hZeroGe + c.signType_3) * (T * (l + s)) + 4 * (c.θ * N) < c.γ₁ * N)
    (hN : ((c.r₀ ^ 2 : ℕ) + 1) * (2 * (T * (l + s))) + (2 * G' + c.θ * N) < N)
    (hg₂ : (c.g₂ + 2 * c.θ) * N + 3 * (c.θ * N) < G) (hMatrixBound_11 : 3 / 5 * (2 * G') + c.θ * N ≤ c.γ₂ * N)
    {Q : idealMvPowerSeries K (depInProof_17 (m + 1))} (hQ : Q ∈ submoduleDep_6 p _ K 1 (c.θ * N)) :
    hcoordEachInl p K m G' * Q ∈ mvPolynomialIffAeval p _ K N (c.k₂.eval (submoduleInProof_329 p K m N)) := by
  have hr : 0 ≤ ((c.r₀ ^ 2 : ℕ) : ℝ) * (T * (l + s)) := mul_nonneg (Nat.cast_nonneg _) hT
  have ha' : (c.hZeroGe : ℝ) ≤ 3 / 5 := by exact_mod_cast ha
  have hb' : (c.signType_3 : ℝ) ≤ 3 / 5 := by exact_mod_cast hb
  have hQ' : ∀ ω : Fin 7 → ℝ, (∀ l, ω l ≤ 1) → Q ∈ submoduleDep_6 p _ K ω (c.θ * N) := fun ω hω =>
    depIffSupport_4.2 fun a ha => (supportIdentitySumLeSumLe hω a).trans_lt (depIffSupport_4.1 hQ a ha)
  have hOT : hcoordEachInl p K m G' * Q ∈ submoduleDep_5 p _ K N :=
    qMemSubmoduleDep_25 (mulMemDep_9 (submoduleDepMembership_13 (ω := 1) (τ := 1) G' le_rfl le_rfl) hQ) (by nlinarith)
  rw [FrameElimCondition.k₂, submoduleIffEval_3, (evalIdentity_428 _ _ _).1, depIdentity_34]
  refine ⟨⟨?_, ?_⟩, fun x hx => ?_⟩
  · rw [FrameElimCondition.h, submoduleEqSubmoduleDep_2, expIdentityIdentity_8]; exact Submodule.mem_inf.2 ⟨by
      simpa only [zero_mul, zero_add] using (mulMemDep_9 (submoduleDepMembership_13
      (ω := valuationLtOne_2 {4, 5, 6}) (τ := 0) G' (by simp [valuationLtOne_2]) (by simp [valuationLtOne_2]))
      (hQ' _ fun l => by simp only [valuationLtOne_2]; split_ifs <;> norm_num)), hOT⟩
  · rw [submoduleEqSubmoduleDep_2]; refine ⟨qMemSubmoduleDep_25 (mulMemDep_9 (submoduleDepMembership_13 (τ := 3 / 5) G' (by simpa [FrameElimCondition.w₂] using ha')
      (by simpa [FrameElimCondition.w₂] using hb')) (hQ' _ fun l => ?_)) hMatrixBound_11, hOT⟩
    fin_cases l <;> simp [FrameElimCondition.w₂] <;> linarith
  obtain ⟨v, hvImpl, rfl⟩ := List.mem_map.1 hx
  have hv0Impl : v ≠ 0 := by rintro rfl; simp at hvImpl
  rw [(evalIdentity_428 _ _ _).2, (evalIdentity_428 _ _ _).2, depIdentity_53, depIdentity_53]
  exact SetLike.le_def.1 (sup_le_sup (sup_le_sup le_rfl (submoduleLeEval c v)) evalEqSubmoduleDep_2.ge)
    (mulMemSubmodule_21 (μ := 2 * (T * (l + s))) (g := (c.g₂ + 2 * c.θ) * N) hv0Impl h0 hh hδ hG hθ
      (by linarith) submoduleLeAdd hc (fun P hP R h1 h2 h3 => supIdentityMemEval c hθ
        (by exact_mod_cast ha'.trans (by norm_num)) (by exact_mod_cast hb'.trans (by norm_num))
        hT hg hγ hN hP h1 h2 h3) hg₂ (by nlinarith) hQ)

omit [CharP K p] in
theorem finrankBound_60 {b : Submodule K (DualSubmoduleDepCarrier p (depInProof_17 (m + 1)) K N)} {F : idealMvPowerSeries K (depInProof_17 (m + 1))}
    {y : Pt p (Fin 7) K} {θ : ℝ}
    (hF : ev K _ y F ≠ 0) (hb : ∀ Q ∈ submoduleDep_6 p _ K 1 θ, F * Q ∈ mvPolynomialIffAeval p _ K N b) :
    (Module.finrank K (submoduleDep_6 p (depInProof_17 (m + 1)) K 1 θ) : ℝ) ≤
      finrankInProof (natDegreeEqPolynomial p _ K N (submoduleDep_4 _ K y (valuationLtOne_2 Finset.univ) θ)) b := by
  have hF0 : F ≠ 0 := fun h => hF (by rw [h, map_zero])
  have hinj : Function.Injective (LinearMap.mulLeft K F) := fun x y h => mul_left_cancel₀ hF0 h
  simp only [finrankInProof]
  rw [le_sub_iff_add_le, (Submodule.equivMapOfInjective _ hinj (submoduleDep_6 p _ K 1 θ)).finrank_eq]
  norm_cast
  refine finrankBound_25 (fun _ ⟨Q, hQ, e⟩ => e ▸ hb Q hQ) (Submodule.disjoint_def.2 ?_)
  rintro _ ⟨Q, hQ, rfl⟩ h
  rw [depIdentity_12] at h
  have e1 : valuationLtOne_2 (Finset.univ : Finset (Fin 7)) = 1 := funext fun l => by simp [valuationLtOne_2]
  have h2 := qMemDep_7 hF (by rw [← e1]; exact h.1)
  have h4 : algebraicIndependentEqZero _ K y Q = 0 :=
    MvPolynomial.support_eq_empty.1 (Finset.eq_empty_of_forall_notMem fun a ha => lt_asymm
      (depIffSupport_4.1 (depMembership_16 (fun _ => zero_le_one) y hQ) a ha)
      (depIffSupport_5.1 (id h2 : _ ∈ submoduleDep_7 p _ K 1 θ) a ha))
  have h5 := congrArg (algebraicIndependentEqZero _ K (-y)) h4
  rw [← trdegIdentity_2, neg_add_cancel, depEqAlgHom, AlgHom.id_apply, map_zero] at h5
  simp [h5]

end ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials
