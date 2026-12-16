import P.AbcPolynomialMethod.AuxiliaryPolynomialWeights.PrimeCharPCondition
import Q.WittVectorsAndTensors.WittAuxiliaryPolynomial.ArithmeticAction
section

noncomputable section
namespace ExplicitBounds.SubspaceTheorem
open ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial

variable {p : ℕ} {K : Type} [CommRing K] {ι : Type} {dep : ι → ℕ}

variable (p) in
private def lexInProof (f : ι → ℤ) (v : elimInr dep) : ℤ := f v.1.1 * (p : ℤ) ^ v.1.2

private theorem finsuppIdentity_87 (f : ι → ℤ) (a : ProjectiveVarietiesCondition dep) :
    Finsupp.weight (lexInProof p (-f)) a = -Finsupp.weight (lexInProof p f) a := by
  simp only [Finsupp.weight_apply, Finsupp.sum, lexInProof, Pi.neg_apply, neg_mul, smul_neg,
    Finset.sum_neg_distrib]

private theorem finsuppEqSum_14 [DecidableEq ι] (T : Finset ι) (a : ProjectiveVarietiesCondition dep) :
    Finsupp.weight (lexInProof p fun l => if l ∈ T then (1 : ℤ) else 0) a = ∑ l ∈ T, (mapDomainEqDegree p a l :
        ℤ) := by
  induction a using Finsupp.induction_linear with
  | zero => simp [mapDomainEqDegree]
  | add a b ha hb =>
    rw [map_add, ha, hb, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    simp only [mapDomainEqDegree, map_add, Nat.cast_add]
  | single v k =>
    by_cases h : v.1.1 ∈ T <;>
      simp [mapDomainEqDegree, lexInProof, Finsupp.weight_single, h, Finset.sum_ite_eq, mul_ite]

private theorem finsuppWeight_17 [Fact p.Prime] {n : ℕ} (a : ProjectiveVarietiesCondition fun _ : ι => n) :
    asIdealEqP p 1 a = (p : ℝ) / (p : ℝ) ^ n * (Finsupp.weight (lexInProof p (1 : ι → ℤ)) a : ℝ) := by
  induction a using Finsupp.induction_linear with
  | zero => simp [asIdealEqP]
  | add a b ha hb => rw [mLeAdd, map_add, Int.cast_add, ha, hb]; ring
  | single v k =>
    simp only [asIdealEqP, Finsupp.weight_single, Pi.one_apply, one_mul, natDegreeBound, lexInProof, nsmul_eq_mul]
    push_cast
    ring

private theorem valueEqZero_640 [Fact p.Prime] {f : ι → ℤ} (hf : ∀ l, 0 ≤ f l) {a : ProjectiveVarietiesCondition
    dep}
    (ha : Finsupp.weight (lexInProof p f) a ≤ 0) {v : elimInr dep} (hvImpl : v ∈
        a.support) : f v.1.1 = 0 := by
  have hp : (0 : ℤ) < (p : ℤ) ^ v.1.2 := pow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) _
  have hav : (0 : ℤ) < (a v : ℤ) := by
      exact_mod_cast Nat.pos_of_ne_zero (Finsupp.mem_support_iff.1 hvImpl)
  have hle : (a v : ℤ) * (f v.1.1 * (p : ℤ) ^ v.1.2) ≤ Finsupp.weight (lexInProof p f) a := by
    rw [Finsupp.weight_apply, Finsupp.sum]
    have := Finset.single_le_sum (f := fun w => a w • lexInProof p f w)
      (fun w _ => nsmul_nonneg (mul_nonneg (hf _) (pow_nonneg (by positivity) _)) _) hvImpl
    simpa [nsmul_eq_mul, lexInProof] using this
  by_contra hNeInProof
  have hf' : 0 < f v.1.1 := lt_of_le_of_ne (hf _) (Ne.symm hNeInProof)
  have := mul_pos hav (mul_pos hf' hp)
  linarith

private theorem mvPolynomialLex_2 [Fact p.Prime] (f : ι → ℤ) (l : ι) (m : ℕ) :
    WittVectorDegrees.AnalyticAtCondition (WittVectorDegrees.mvPolynomialInProof_14 K (lexInProof (dep := dep) p f)) (f l) m (aevalIdentity p dep K l) := by
  intro j _
  by_cases hj : j < dep l
  · have h : (aevalIdentity p dep K l).coeff j = X (⟨(l, j), hj⟩ : elimInr dep) := dite_eq_left hj
    rw [h]
    exact WittVectorDegrees.mvPolynomialMembership_2 (R := K) (lexInProof p f) _
  · have h0 : (aevalIdentity p dep K l).coeff j = 0 := by simp [aevalIdentity, hj]
    rw [h0]
    exact zero_mem _

private theorem mvPolynomialLex [Fact p.Prime] (f : ι → ℤ) (c : WittVector p K) (m : ℕ) :
    WittVectorDegrees.AnalyticAtCondition (WittVectorDegrees.mvPolynomialInProof_14 K (lexInProof (dep := dep) p f)) 0 m (WittVector.map (C : K →+* idealMvPowerSeries K dep)
        c) := by
  intro j _
  rw [WittVector.map_coeff, zero_mul]
  exact WittVectorDegrees.mvPolynomialMembership _ _

private theorem finsuppEqPow_7 [Fact p.Prime] {x : WittVector p (idealMvPowerSeries K dep)} {f : ι → ℤ} {γ :
    ℤ} {m : ℕ}
    (h₁ : WittVectorDegrees.AnalyticAtCondition (WittVectorDegrees.mvPolynomialInProof_14 K (lexInProof p f)) γ m x)
    {γ' : ℤ} (h₂ : WittVectorDegrees.AnalyticAtCondition (WittVectorDegrees.mvPolynomialInProof_14 K (lexInProof p (-f))) γ' m x) (hγ : γ' = -γ) {j : ℕ} (hj :
        j ≤ m)
    {a : ProjectiveVarietiesCondition dep} (ha : a ∈ (x.coeff j).support) :
    Finsupp.weight (lexInProof p f) a = γ * (p : ℤ) ^ j := by
  subst hγ
  have e₁ := WittVectorDegrees.mvPolynomialIffSupport.1 (h₁ j hj) a ha
  have e₂ := WittVectorDegrees.mvPolynomialIffSupport.1 (h₂ j hj) a ha
  rw [finsuppIdentity_87] at e₂
  linarith

private theorem wittVectorTeichmuller_6 [Fact p.Prime] {S : Type} [CommRing S] {Φ : WittVectorDegrees.MulCompatibleAddSubgroups S} {s : ℤ} {m : ℕ}
    {y : WittVector p S} (hy : WittVectorDegrees.AnalyticAtCondition Φ s m y) (n : ℕ) :
    WittVectorDegrees.AnalyticAtCondition Φ (s * ((n - 1 : ℕ) : ℤ)) m (wittVector_17 p n y) := by
  have ht : WittVectorDegrees.AnalyticAtCondition Φ s m (WittVector.teichmuller p (y.coeff 0)) :=
    WittVectorDegrees.AnalyticAtCondition.lamWittVector (by simpa using hy 0 (Nat.zero_le m))
  have hvImpl : WittVectorDegrees.AnalyticAtCondition Φ s m (-(y - WittVector.teichmuller p (y.coeff 0))) := by
    rw [neg_sub, sub_eq_add_neg]
    exact ht.add hy.existsCharZeroIsAlgClosed
  unfold wittVector_17
  refine WittVectorDegrees.AnalyticAtCondition.mprInProof fun i hi => ((ht.pow _).mul (hvImpl.pow _)).of_eqImpl ?_
  have hi' : i < n := Finset.mem_range.1 hi
  have e : ((n - 1 : ℕ) : ℤ) = ((n - 1 - i : ℕ) : ℤ) + (i : ℤ) := by
    rw [← Nat.cast_add]
    congr 1
    omega
  rw [e]
  ring

private theorem mvPolynomialGtAevalIdentity_2 [Fact p.Prime] {n : ℕ} {β : Type} [Fintype β] (c : β → WittVector p K)
    (l : β → ι) (f : ι → ℤ) {γ : ℤ} (hf : ∀ b, f (l b) = γ) (m : ℕ) :
    WittVectorDegrees.AnalyticAtCondition (WittVectorDegrees.mvPolynomialInProof_14 K (lexInProof p f)) γ m
      (∑ b, WittVector.map (C : K →+* idealMvPowerSeries K fun _ : ι => n) (c b) * aevalIdentity p (fun _ : ι => n) K (l b)) :=
  WittVectorDegrees.AnalyticAtCondition.mprInProof fun b _ =>
    ((mvPolynomialLex f (c b) m).mul (mvPolynomialLex_2 f (l b) m)).of_eqImpl (by
        rw [hf, zero_add])

theorem rangeDsimp : PrimeWittVectorCondition_8 := by
  intro p _ K _ ι n β _ c l j hj a ha
  constructor
  · intro v hvImpl
    classical
    let g : ι → ℤ := fun i => if i ∈ Set.range l then 0 else 1
    have hg : ∀ i, 0 ≤ g i := fun i => by dsimp only [g]; split_ifs <;> norm_num
    have h := mvPolynomialGtAevalIdentity_2 (K := K) (n := n) c l g (γ := 0) (fun b => if_pos ⟨b, rfl⟩) j j le_rfl
    have hw := WittVectorDegrees.mvPolynomialIffSupport.1 h a ha
    rw [zero_mul] at hw
    have h0 := valueEqZero_640 hg hw hvImpl
    by_contra hn
    simp only [g, if_neg hn] at h0
    exact one_ne_zero h0
  · have h₁ := mvPolynomialGtAevalIdentity_2 (K := K) (n := n) c l 1 (γ := 1) (fun _ => rfl) j
    have h₂ := mvPolynomialGtAevalIdentity_2 (K := K) (n := n) c l (-1) (γ := -1) (fun _ => rfl) j
    have hw := finsuppEqPow_7 h₁ h₂ rfl le_rfl ha
    rw [finsuppWeight_17, hw]
    push_cast
    ring

private theorem mvPolynomialLex_3 [Fact p.Prime] {K : Type} [Field K] (m N : ℕ) (i : Fin N) (f : Fin (N +
    1) → ℤ) :
    WittVectorDegrees.AnalyticAtCondition (WittVectorDegrees.mvPolynomialInProof_14 K (lexInProof p f)) (f 0 * m + f i.succ) m (wittVectorAevalIdentity_3 p K m N i) :=
  ((wittVectorTeichmuller_6 (mvPolynomialLex_2 (K := K) (dep := fun _ : Fin (N + 1) => m + 1) f 0 m) (m +
      1)).mul
    (mvPolynomialLex_2 f i.succ m)).of_eqImpl (by simp)

theorem keySucc : PrimeCharPCondition_32 := by
  intro p _ K _ _ m N i j hj a ha
  have key : ∀ l : Fin (N + 1), (mapDomainEqDegree p a l : ℤ) =
      ((if (0 : Fin (N + 1)) ∈ ({l} : Finset (Fin (N + 1))) then 1 else 0) * m +
        (if i.succ ∈ ({l} : Finset (Fin (N + 1))) then 1 else 0)) * (p : ℤ) ^ j := by
    intro l
    have h₁ := mvPolynomialLex_3 (p := p) (K := K) m N i fun k => if k ∈ ({l} : Finset (Fin (N +
        1))) then 1 else 0
    have h₂ := mvPolynomialLex_3 (p := p) (K := K) m N i
      (-fun k => if k ∈ ({l} : Finset (Fin (N + 1))) then 1 else 0)
    have hw := finsuppEqPow_7 h₁ h₂ (by simp only [Pi.neg_apply]; ring) (Nat.lt_succ_iff.1 hj) ha
    rw [finsuppEqSum_14, Finset.sum_singleton] at hw
    exact hw
  have h0 : (0 : Fin (N + 1)) ≠ i.succ := (Fin.succ_ne_zero i).symm
  refine ⟨?_, ?_, fun k hk => ?_⟩
  · have h := key 0
    simp only [Finset.mem_singleton, ↓reduceIte, if_neg h0.symm, one_mul, add_zero] at h
    exact_mod_cast h
  · have h := key i.succ
    simp only [Finset.mem_singleton, ↓reduceIte, if_neg h0, zero_mul, zero_add, one_mul] at h
    exact_mod_cast h
  · have h := key k.succ
    have h1 : (0 : Fin (N + 1)) ≠ k.succ := (Fin.succ_ne_zero k).symm
    have h2 : i.succ ≠ k.succ := fun e => hk (Fin.succ_inj.1 e).symm
    simp only [Finset.mem_singleton, if_neg h1, if_neg h2, zero_mul, add_zero] at h
    exact_mod_cast h

private theorem mvPolynomialGtAevalIdentity [Fact p.Prime] {n N : ℕ} (c : Fin N → WittVector p K) (u e : ι) (y :
    Fin N → ι)
    (f : ι → ℤ) (hf : ∀ k, f u = f e + f (y k)) (m : ℕ) :
    WittVectorDegrees.AnalyticAtCondition (WittVectorDegrees.mvPolynomialInProof_14 K (lexInProof p f)) (f u) m
      (aevalIdentity p (fun _ : ι => n) K u - aevalIdentity p (fun _ : ι => n) K e *
        ∑ k, WittVector.map (C : K →+* idealMvPowerSeries K fun _ : ι => n) (c k) * aevalIdentity p (fun _ : ι => n) K (y
            k)) := by
  rw [sub_eq_add_neg]
  exact (mvPolynomialLex_2 f u m).add (WittVectorDegrees.AnalyticAtCondition.existsCharZeroIsAlgClosed (((mvPolynomialLex_2 f e m).mul
    (mvPolynomialGtAevalIdentity_2 (n := n) c y f (γ := f u - f e) (fun k => by linarith [hf k]) m)).of_eqImpl (by ring)))

theorem keyInProof_2 : PrimeWittVectorCondition_9 := by
  intro p _ K _ ι _ n N c u e y maxInProof_112 hy hinj j hj a ha
  have key : ∀ T : Finset ι, (∀ k, (if u ∈ T then (1 : ℤ) else 0) =
      (if e ∈ T then 1 else 0) + (if y k ∈ T then 1 else 0)) →
      ∑ l ∈ T, (mapDomainEqDegree p a l : ℤ) = (if u ∈ T then 1 else 0) * (p : ℤ) ^ j := by
    intro T hT
    have h₁ := mvPolynomialGtAevalIdentity (n := n) c u e y (fun l => if l ∈ T then (1 : ℤ) else 0) hT j
    have h₂ := mvPolynomialGtAevalIdentity (n := n) c u e y (-fun l => if l ∈ T then (1 : ℤ) else 0)
      (fun k => by simp only [Pi.neg_apply]; rw [hT k]; ring) j
    rw [← finsuppEqSum_14]
    exact finsuppEqPow_7 h₁ h₂ rfl le_rfl ha
  have hu : u ∉ Finset.univ.image y := by
    simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
    exact fun k => (hy k).1
  refine ⟨fun v hvImpl => ?_, ?_, ?_⟩
  · let A : Finset ι := insert u (insert e (Finset.univ.image y))
    let g : ι → ℤ := fun l => if l ∈ A then 0 else 1
    have hg : ∀ l, 0 ≤ g l := fun l => by dsimp only [g]; split_ifs <;> norm_num
    have hyA : ∀ k, y k ∈ A := fun k =>
      Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _
          (Finset.mem_univ _)))
    have hMem_23 : u ∈ A := Finset.mem_insert_self _ _
    have germInProof_15 : e ∈ A := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
    have h := mvPolynomialGtAevalIdentity (n := n) c u e y g
      (fun k => by simp only [g, if_pos hMem_23, if_pos germInProof_15, if_pos (hyA k), add_zero]) j j le_rfl
    have hw := WittVectorDegrees.mvPolynomialIffSupport.1 h a ha
    simp only [g, if_pos hMem_23, zero_mul] at hw
    have h0 := valueEqZero_640 hg hw hvImpl
    by_cases hA : v.1.1 ∈ A
    · simpa [A, Finset.mem_insert, Finset.mem_image, or_assoc] using hA
    · simp only [g, if_neg hA] at h0
      exact absurd h0 one_ne_zero
  · have h := key {u, e} (fun k => by
      rw [if_pos (Finset.mem_insert_self _ _), if_pos (Finset.mem_insert_of_mem
          (Finset.mem_singleton_self _)),
        if_neg (by simp [(hy k).1, (hy k).2])]
      ring)
    rw [Finset.sum_pair maxInProof_112, if_pos (Finset.mem_insert_self _ _), one_mul] at h
    exact_mod_cast h
  · have he : e ∉ insert u (Finset.univ.image y) := by
      simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and, not_or, not_exists]
      exact ⟨maxInProof_112.symm, fun k => (hy k).2⟩
    have h := key (insert u (Finset.univ.image y)) (fun k => by
      rw [if_pos (Finset.mem_insert_self _ _), if_neg he,
        if_pos (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ _)))]
      ring)
    rw [Finset.sum_insert hu, Finset.sum_image (fun a _ b _ hab => hinj hab), if_pos
        (Finset.mem_insert_self _ _),
      one_mul] at h
    exact_mod_cast h

end ExplicitBounds.SubspaceTheorem
