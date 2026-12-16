module
public import P.AbcPolynomialMethod.NumberFieldAtomBounds.MonomialMemSubmoduleDep

@[expose] public section

noncomputable section
namespace ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials.SupportMonomialSubsetWeightTheory
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {m : ℕ}

theorem addBound_93 (l : Fin 7) : depInProof_17 (m + 1) l ≤ m + 1 := by unfold depInProof_17; split_ifs <;> omega

theorem addPos_15 (l : Fin 7) : 0 < depInProof_17 (m + 1) l := by unfold depInProof_17; split_ifs <;> omega

def iNotMem_2 (m : ℕ) (l : Fin 7) : elimInr (depInProof_17 (m + 1)) := ⟨(l, 0), addPos_15 l⟩

omit [Fact p.Prime] in
theorem aevalIdentityEqBottom (l : Fin 7) : (aevalIdentity p (depInProof_17 (m + 1)) K l).coeff 0 = X (iNotMem_2 m l) := by
  simp [aevalIdentity, iNotMem_2, addPos_15 l]

omit [Fact p.Prime] in
theorem supIdentityEqCastLE (i : Fin 2) : supIdentity p K m (grpOver p _ K (X i)) = X (iNotMem_2 m (i.castLE (by norm_num))) ^ p ^ m := by
  have hb : grpOver p (depInProof 2 (m + 1)) K (X i) = X ⟨(i, 0), Nat.succ_pos m⟩ ^ p ^ m := by
    simp [grpOver, aevalIdentity]
  rw [hb, map_pow]
  congr 1
  rw [supIdentity, ev]
  refine (MvPolynomial.aeval_X _ _).trans ?_
  fin_cases i <;> exact aevalIdentityEqBottom _

theorem wittVectorEqAdd_3 (z : Fin 7 → ℤ) (l : Fin 7) :
    algebraicIndependentEqZero _ K (wittVector_2 p K z) (X (iNotMem_2 m l)) = (z l : idealMvPowerSeries K (depInProof_17 (m + 1))) + X (iNotMem_2 m l) := by
  rw [algebraicIndependentEqZero, ev]
  refine (MvPolynomial.aeval_X _ _).trans ?_
  show ((Pt.map (C : K →+* idealMvPowerSeries K (depInProof_17 (m + 1))) (wittVector_2 p K z) + aevalIdentity p (depInProof_17 (m + 1)) K) l).coeff 0 = _
  rw [Pi.add_apply, WittVector.add_coeff_zero, aevalIdentityEqBottom]
  congr 1
  show C (WittVector.constantCoeff (z l : WittVector p K)) = _
  rw [map_intCast, map_intCast]

theorem wittVectorEqPow [CharP K p] (z : Fin 7 → ℤ) (l : Fin 7) :
    algebraicIndependentEqZero _ K (wittVector_2 p K z) (X (iNotMem_2 m l) ^ p ^ m) = (z l : idealMvPowerSeries K (depInProof_17 (m + 1))) + X (iNotMem_2 m l) ^ p ^ m := by
  rw [map_pow, wittVectorEqAdd_3, add_pow_char_pow]
  congr 1
  have h := congrArg (ZMod.castHom (dvd_refl p) (idealMvPowerSeries K (depInProof_17 (m + 1))))
    (ZMod.pow_card_pow (p := p) (n := m) (z l : ZMod p))
  simpa only [map_pow, map_intCast] using h

private theorem depMembership_13 {ι : Type} {dep : ι → ℕ} (ω : ι → ℝ) (v : elimInr dep) (k : ℕ) :
    (X v ^ k : idealMvPowerSeries K dep) ∈ submoduleDep_2 p dep K ω (k * (ω v.1.1 * natDegreeBound p v)) := by
  rw [X_pow_eq_monomial, depIffSupport_2]
  intro a ha
  rw [Finset.mem_singleton.1 (support_monomial_subset ha)]
  simp [asIdealEqP, Finsupp.weight_apply, Finsupp.sum_single_index]

private theorem qMemSubmoduleDep_24 {ι : Type} {dep : ι → ℕ} {ω : ι → ℝ} {γ θ : ℝ} {Q : idealMvPowerSeries K dep}
    (h : Q ∈ submoduleDep_2 p dep K ω γ) (ht : θ < γ) : Q ∈ submoduleDep_7 p dep K ω θ :=
  depIffSupport_5.2 fun a ha => by rw [depIffSupport_2.1 h a ha]; exact ht

private theorem qMemDep_12 {ι : Type} {dep : ι → ℕ} {ω : ι → ℝ} {γ δ : ℝ} {Q : idealMvPowerSeries K dep}
    (h : Q ∈ submoduleDep_2 p dep K ω γ) (hγ : γ ≤ δ) : Q ∈ submoduleDep p dep K ω δ :=
  depIffSupport.2 fun a ha => (depIffSupport_2.1 h a ha).le.trans hγ

private theorem aevalMemSubmoduleDep_5 {σ ι : Type} {dep : ι → ℕ} {ω : ι → ℝ} (g : σ → idealMvPowerSeries K dep) (w : σ → ℝ)
    (hg : ∀ s, g s ∈ submoduleDep p dep K ω (w s)) {P : MvPolynomial σ K} {γ : ℝ}
    (hP : ∀ a ∈ P.support, (a.sum fun s c => (c : ℝ) * w s) ≤ γ) : aeval g P ∈ submoduleDep p dep K ω γ := by
  classical
  rw [P.as_sum, map_sum]
  refine Submodule.sum_mem _ fun a ha => ?_
  rw [aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
  refine Submodule.smul_mem _ _ (depIffSupport.2 fun b hb => (depIffSupport.1 ?_ b hb).trans (hP a ha))
  simp only [Finsupp.prod, Finsupp.sum]
  induction a.support using Finset.induction_on with
  | empty => simpa using powMemDep (Submodule.zero_mem (submoduleDep p dep K ω 0)) 0
  | insert s t hs ih =>
    rw [Finset.prod_insert hs, Finset.sum_insert hs]
    exact mulMemDep (powMemDep (hg s) _) ih

private theorem powMemSubmoduleDep_6 (ω : Fin 7 → ℝ) {l : Fin 7} (hl : l ≠ 6) :
    (X (iNotMem_2 m l) ^ p ^ m : idealMvPowerSeries K (depInProof_17 (m + 1))) ∈ submoduleDep_2 p _ K ω (ω l) := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have h := depMembership_13 (p := p) (K := K) ω (iNotMem_2 m l) (p ^ m)
  have key : ((p ^ m : ℕ) : ℝ) * (ω (iNotMem_2 m l).1.1 * natDegreeBound p (iNotMem_2 m l)) = ω l := by
    simp only [iNotMem_2, natDegreeBound, depInProof_17, hl, ↓reduceIte, zero_add, Nat.cast_pow]
    field_simp
    ring
  rwa [key] at h

theorem powMemSubmoduleDep_10 {l : Fin 7} (hl : l ≠ 6) : (X (iNotMem_2 m l) ^ p ^ m : idealMvPowerSeries K (depInProof_17 (m + 1))) ∈ submoduleDep_2 p _ K 1 1 :=
  powMemSubmoduleDep_6 1 hl

theorem supIdentityMemSubmoduleDep {f : MvPolynomial (Fin 2) K} {δ : ℕ} (hf : f.IsHomogeneous δ) {ω : Fin 7 → ℝ} {τ : ℝ}
    (h0 : ω 0 ≤ τ) (h1 : ω 1 ≤ τ) : supIdentity p K m (grpOver p _ K f) ∈ submoduleDep p _ K ω (τ * δ) := by
  have e := congrArg (· f) (aeval_unique ((supIdentity p K m).comp (grpOver p (depInProof 2 (m + 1)) K)))
  simp only [AlgHom.comp_apply] at e
  rw [e]
  refine aevalMemSubmoduleDep_5 _ (fun _ => τ) (fun i => ?_) fun a ha => ?_
  · show supIdentity p K m (grpOver p _ K (X i)) ∈ _
    rw [supIdentityEqCastLE]
    have hl : i.castLE (by norm_num : 2 ≤ 7) ≠ 6 := by fin_cases i <;> decide
    refine qMemDep_12 (powMemSubmoduleDep_6 ω hl) ?_
    fin_cases i
    · exact h0
    · exact h1
  · have hd := hf (mem_support_iff.1 ha)
    simp only [Finsupp.weight_apply, Pi.one_apply, smul_eq_mul, mul_one] at hd
    rw [← hd, Finsupp.sum, Finsupp.sum, Nat.cast_sum, Finset.mul_sum]
    exact le_of_eq (Finset.sum_congr rfl fun _ _ => mul_comm _ _)

theorem supIdentityMemSubmoduleDep_2 {γ : ℝ} {P : idealMvPowerSeries K (depInProof 2 (m + 1))} (h : P ∈ submoduleDep p _ K 1 γ) : supIdentity p K m P ∈ submoduleDep p _ K 1 γ := by
  rw [supIdentity, ev]
  refine aevalMemSubmoduleDep_5 _ (fun v => natDegreeBound p v) (fun v => ?_) fun a ha => ?_
  · obtain ⟨⟨i, j⟩, hj⟩ := v
    have hd : depInProof_17 (m + 1) (i.castLE (by norm_num : 2 ≤ 7)) = m + 1 := by fin_cases i <;> rfl
    have hj' : j < depInProof_17 (m + 1) (i.castLE (by norm_num : 2 ≤ 7)) := by rw [hd]; exact hj
    have hu : ![aevalIdentity p (depInProof_17 (m + 1)) K 0, aevalIdentity p (depInProof_17 (m + 1)) K 1] i =
        aevalIdentity p (depInProof_17 (m + 1)) K (i.castLE (by norm_num)) := by fin_cases i <;> rfl
    have h := depMembership_13 (p := p) (K := K) (1 : Fin 7 → ℝ) ⟨(i.castLE (by norm_num : 2 ≤ 7), j), hj'⟩ 1
    rw [pow_one, Nat.cast_one, Pi.one_apply, one_mul, one_mul] at h
    refine qMemDep_12 (γ := natDegreeBound p (⟨(i.castLE (by norm_num : 2 ≤ 7), j), hj'⟩ : elimInr (depInProof_17 (m + 1)))) ?_ (le_of_eq ?_)
    · show (![aevalIdentity p (depInProof_17 (m + 1)) K 0, aevalIdentity p (depInProof_17 (m + 1)) K 1] i).coeff j ∈ _
      rw [hu]
      simpa only [aevalIdentity, WittVector.coeff_mk, hj', ↓reduceDIte] using h
    · simp only [natDegreeBound, hd, depInProof]
  · simpa [asIdealEqP, Finsupp.weight_apply] using depIffSupport.1 h a ha

theorem addMemSubmoduleDep_3 {ω : Fin 7 → ℝ} (h : ω 6 = 1) : (X (iNotMem_2 m 6) : idealMvPowerSeries K (depInProof_17 (m + 1))) ∈ submoduleDep_2 p _ K ω 1 := by
  have hx := depMembership_13 (p := p) (K := K) ω (iNotMem_2 m 6) 1
  have key : ((1 : ℕ) : ℝ) * (ω (iNotMem_2 m 6).1.1 * natDegreeBound p (iNotMem_2 m 6)) = 1 := by
    have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
    simp only [iNotMem_2, natDegreeBound, depInProof_17, ↓reduceIte, h, zero_add, pow_one, Nat.cast_one, one_mul]
    exact div_self hp
  rwa [key, pow_one] at hx

variable (p K m) in
def matrixZMod (v : Fin 3) : idealMvPowerSeries K (depInProof_17 (m + 1)) := supIdentity p K m (grpOver p _ K (![X 0, X 1, X 0 + X 1] v)) - X (iNotMem_2 m 6)

theorem qMembership (v : Fin 3) : matrixZMod p K m v ∈ submoduleDep_2 p _ K 1 1 := by
  have h6Impl : (X (iNotMem_2 m 6) : idealMvPowerSeries K (depInProof_17 (m + 1))) ∈ submoduleDep_2 p _ K 1 1 := addMemSubmoduleDep_3 rfl
  have hx : ∀ i : Fin 2, supIdentity p K m (grpOver p _ K (X i)) ∈ submoduleDep_2 p _ K 1 1 := fun i => by
    rw [supIdentityEqCastLE]
    exact powMemSubmoduleDep_10 (by fin_cases i <;> decide)
  fin_cases v
  · exact Submodule.sub_mem _ (hx 0) h6Impl
  · exact Submodule.sub_mem _ (hx 1) h6Impl
  · refine Submodule.sub_mem _ ?_ h6Impl
    show supIdentity p K m (grpOver p _ K (X 0 + X 1)) ∈ _
    rw [map_add, map_add]
    exact Submodule.add_mem _ (hx 0) (hx 1)

theorem wittVectorEqMatrixZMod [CharP K p] (v : Fin 3) (z : Fin 2 → ℤ) :
    algebraicIndependentEqZero _ K (wittVector_2 p K (univToList_2 v z)) (matrixZMod p K m v) = matrixZMod p K m v := by
  have hx : ∀ i : Fin 2, algebraicIndependentEqZero _ K (wittVector_2 p K (univToList_2 v z)) (supIdentity p K m (grpOver p _ K (X i))) =
      ((z i : ℤ) : idealMvPowerSeries K (depInProof_17 (m + 1))) + supIdentity p K m (grpOver p _ K (X i)) := fun i => by
    rw [supIdentityEqCastLE, wittVectorEqPow]
    congr 2
    fin_cases i <;> fin_cases v <;> rfl
  have h6Impl : algebraicIndependentEqZero _ K (wittVector_2 p K (univToList_2 v z)) (X (iNotMem_2 m 6)) =
      ((![z 0, z 1, z 0 + z 1] v : ℤ) : idealMvPowerSeries K (depInProof_17 (m + 1))) + X (iNotMem_2 m 6) := wittVectorEqAdd_3 _ 6
  unfold matrixZMod
  rw [map_sub, h6Impl]
  fin_cases v <;> simp at hx ⊢
  all_goals simp [hx]
  all_goals ring

theorem matrixZModMemSubmodule [CharP K p] (v : Fin 3) {θ : ℝ} {i : ℕ} (hi : θ < i) :
    matrixZMod p K m v ^ i ∈ submoduleInProof_210 p K m v θ := by
  have h1 : (valuationLtOne_2 (Finset.univ : Finset (Fin 7)) : Fin 7 → ℝ) = 1 := funext fun l => by simp [valuationLtOne_2]
  rw [submoduleInProof_210]
  refine (Submodule.mem_iInf _).2 fun z => ?_
  show algebraicIndependentEqZero _ K (wittVector_2 p K (univToList_2 v z)) (matrixZMod p K m v ^ i) ∈ submoduleDep_7 p _ K (valuationLtOne_2 Finset.univ) θ
  rw [map_pow, wittVectorEqMatrixZMod, h1]
  exact qMemSubmoduleDep_24 (by simpa using powMemDep_2 (qMembership (p := p) (K := K) (m := m) v) i) hi

theorem mulMemSubmodule_11 {v : Fin 3} {θ : ℝ} {Q : idealMvPowerSeries K (depInProof_17 (m + 1))} (h : Q ∈ submoduleInProof_210 p K m v θ)
    (R : idealMvPowerSeries K (depInProof_17 (m + 1))) : Q * R ∈ submoduleInProof_210 p K m v θ := by
  rw [submoduleInProof_210] at h ⊢
  exact (Submodule.mem_iInf _).2 fun z =>
    mulMemDep_5 (valueNonneg_21 _) ((Submodule.mem_iInf _).1 h z) R

theorem supIdentityMemSubmodule_2 [CharP K p] (v : Fin 3) {G : ℕ} {θ g σ N : ℝ} (hg : g + θ < G) (hN : G + σ ≤ N)
    {W : idealMvPowerSeries K (depInProof_17 (m + 1))} (hW : W ∈ submoduleDep_6 p _ K 1 σ) :
    supIdentity p K m (grpOver p _ K (![X 0, X 1, X 0 + X 1] v)) ^ G * W ∈
      (submoduleInProof_210 p K m v θ ⊓ submoduleDep_5 p _ K N) ⊔ (submoduleDep_7 p _ K (valuationLtOne_2 {6}) g ⊓ submoduleDep_5 p _ K N) := by
  have hL : supIdentity p K m (grpOver p _ K (![X 0, X 1, X 0 + X 1] v)) = matrixZMod p K m v + X (iNotMem_2 m 6) := by
    rw [matrixZMod, sub_add_cancel]
  have h6Impl : (X (iNotMem_2 m 6) : idealMvPowerSeries K (depInProof_17 (m + 1))) ∈ submoduleDep_2 p _ K 1 1 := addMemSubmoduleDep_3 rfl
  have hMulLeOne_2 : (X (iNotMem_2 m 6) : idealMvPowerSeries K (depInProof_17 (m + 1))) ∈ submoduleDep_2 p _ K (valuationLtOne_2 {6}) 1 := addMemSubmoduleDep_3 (by simp [valuationLtOne_2])
  rw [hL, add_pow, Finset.sum_mul]
  refine Submodule.sum_mem _ fun i hi => ?_
  have hLtSuccIffIdentity_5 : i ≤ G := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
  rw [show matrixZMod p K m v ^ i * X (iNotMem_2 m 6) ^ (G - i) * (G.choose i : idealMvPowerSeries K (depInProof_17 (m + 1))) * W =
    G.choose i • (matrixZMod p K m v ^ i * (X (iNotMem_2 m 6) ^ (G - i) * W)) by rw [nsmul_eq_mul]; ring]
  refine nsmul_mem ?_ _
  have hT : matrixZMod p K m v ^ i * (X (iNotMem_2 m 6) ^ (G - i) * W) ∈ submoduleDep_5 p _ K N := by
    have h1 := mulMemDep_9 (qMemDep_12 (powMemDep_2 (qMembership (p := p) (K := K) (m := m) v) i) le_rfl)
      (mulMemDep_9 (qMemDep_12 (powMemDep_2 h6Impl (G - i)) le_rfl) hW)
    refine depIffSupport_4.2 fun a ha => (depIffSupport_4.1 h1 a ha).trans_le ?_
    rw [Nat.cast_sub hLtSuccIffIdentity_5]
    linarith
  by_cases hθ : θ < i
  · exact Submodule.mem_sup_left (Submodule.mem_inf.2 ⟨mulMemSubmodule_11 (matrixZModMemSubmodule v hθ) _, hT⟩)
  ·
    replace hθ := not_lt.1 hθ
    refine Submodule.mem_sup_right (Submodule.mem_inf.2 ⟨?_, hT⟩)
    rw [mul_left_comm]
    have hg' : g < ((G - i : ℕ) : ℝ) * 1 := by
      rw [Nat.cast_sub hLtSuccIffIdentity_5]
      linarith
    have hR : matrixZMod p K m v ^ i * W ∈ submoduleDep_3 p _ K (valuationLtOne_2 {6}) 0 :=
      depIffSupport_3.2 fun a _ => degreeNonneg (valueNonneg_21 _) a
    have h := mulMemDep_6 (qMemSubmoduleDep_24 (powMemDep_2 hMulLeOne_2 (G - i)) hg') hR
    rwa [add_zero] at h

end ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials.SupportMonomialSubsetWeightTheory
