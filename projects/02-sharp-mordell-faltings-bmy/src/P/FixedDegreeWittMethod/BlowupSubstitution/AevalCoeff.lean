module
public import P.FixedDegreeWittMethod.BlowupSubstitution.Shift

@[expose] public section

noncomputable section
namespace Arithmetic.V.GrowthSteps
open MvPolynomial ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials
open Arithmetic.WittVectorMethod.Core (rowInProof)

variable {p : ℕ} {m : ℕ}

section HermiteCondition

private lemma hermiteConditionGtAdd {ι S : Type} [CommRing S] (w : ℕ) :
    HermiteCondition p m w (0 : idealMvPowerSeries S fun _ : ι => m + 1) := by
  intro a ha; simp at ha

private lemma hermiteCondition {ι S : Type} [CommRing S] {w w' : ℕ} (h : w' ≤ w)
    {P : idealMvPowerSeries S fun _ : ι => m + 1} (hP : HermiteCondition p m w P) : HermiteCondition p m w' P :=
  fun a ha => h.trans (hP a ha)

private lemma memUnionSupportAdd {ι S : Type} [CommRing S] {w : ℕ} {P Q : idealMvPowerSeries S fun _ : ι => m + 1}
    (hP : HermiteCondition p m w P) (hQ : HermiteCondition p m w Q) : HermiteCondition p m w (P + Q) := by
  classical
  intro a ha
  rcases Finset.mem_union.mp (support_add ha) with h | h
  exacts [hP a h, hQ a h]

private lemma supportNeg {ι S : Type} [CommRing S] {w : ℕ} {P : idealMvPowerSeries S fun _ : ι => m + 1}
    (hP : HermiteCondition p m w P) : HermiteCondition p m w (-P) := by
  intro a ha; rw [support_neg] at ha; exact hP a ha

private lemma subEqAddNegSupportNeg {ι S : Type} [CommRing S] {w : ℕ} {P Q : idealMvPowerSeries S fun _ : ι => m + 1}
    (hP : HermiteCondition p m w P) (hQ : HermiteCondition p m w Q) : HermiteCondition p m w (P - Q) := by
  rw [sub_eq_add_neg]; exact memUnionSupportAdd hP (supportNeg hQ)

private lemma memAddSupportMul {ι S : Type} [CommRing S] {w w' : ℕ} {P Q : idealMvPowerSeries S fun _ : ι => m + 1}
    (hP : HermiteCondition p m w P) (hQ : HermiteCondition p m w' Q) : HermiteCondition p m (w + w') (P * Q) := by
  classical
  intro a ha
  obtain ⟨b, hb, c, hc, rfl⟩ := Finset.mem_add.mp (support_mul P Q ha)
  rw [map_add]; exact Nat.add_le_add (hP b hb) (hQ c hc)

private lemma zeroLe_2 {ι S : Type} [CommRing S] {w : ℕ} (P : idealMvPowerSeries S fun _ : ι => m + 1)
    {Q : idealMvPowerSeries S fun _ : ι => m + 1} (hQ : HermiteCondition p m w Q) : HermiteCondition p m w (P * Q) := by
  simpa using memAddSupportMul (w := 0) (fun a _ => Nat.zero_le _) hQ

private lemma sumMembership_6 {ι S γ : Type} [CommRing S] {w : ℕ} (s : Finset γ)
    (f : γ → idealMvPowerSeries S fun _ : ι => m + 1) (h : ∀ k ∈ s, HermiteCondition p m w (f k)) :
    HermiteCondition p m w (∑ k ∈ s, f k) :=
  Finset.sum_induction f (HermiteCondition p m w) (fun _ _ => memUnionSupportAdd) (hermiteConditionGtAdd w) h

private lemma succPowSucc_9 {ι S : Type} [CommRing S] {w : ℕ} {P : idealMvPowerSeries S fun _ : ι => m + 1}
    (hP : HermiteCondition p m w P) (k : ℕ) : HermiteCondition p m (k * w) (P ^ k) := by
  induction k with
  | zero => intro a _; simp
  | succ k ih => rw [pow_succ, Nat.succ_mul]; exact memAddSupportMul ih hP

private lemma sumMemProd_3 {ι S γ : Type} [CommRing S] (s : Finset γ) (w : γ → ℕ)
    (f : γ → idealMvPowerSeries S fun _ : ι => m + 1) (h : ∀ k ∈ s, HermiteCondition p m (w k) (f k)) :
    HermiteCondition p m (∑ k ∈ s, w k) (∏ k ∈ s, f k) := by
  classical
  induction s using Finset.induction_on with
  | empty => intro a _; simp
  | insert k s hk ih =>
    rw [Finset.sum_insert hk, Finset.prod_insert hk]
    exact memAddSupportMul (h k (Finset.mem_insert_self k s))
      (ih fun k' hk' => h k' (Finset.mem_insert_of_mem hk'))

private lemma finsuppEqInl {ι : Type} (a : elimInr (fun _ : ι => m + 1) →₀ ℕ) :
    Finsupp.weight (fun v : elimInr (fun _ : ι => m + 1) => depInProof_2 p m v.1.2) a =
      ∑ v ∈ a.support, a v * depInProof_2 p m v.1.2 := by
  rw [Finsupp.weight_apply, Finsupp.sum]; rfl

private lemma valuePos_35 [Fact p.Prime] {j : ℕ} (hj : j < m + 1) : 0 < depInProof_2 p m j :=
  Nat.mul_pos (pow_pos (Fact.out : p.Prime).pos _) (by omega)

private lemma addGt_23 {ι S : Type} [CommRing S] (v : elimInr fun _ : ι => m + 1) :
    HermiteCondition p m (depInProof_2 p m v.1.2) (X v : idealMvPowerSeries S fun _ : ι => m + 1) := by
  classical
  intro a ha
  have ha' := support_monomial_subset (s := Finsupp.single v 1) (a := (1 : S)) ha
  rw [Finset.mem_singleton] at ha'
  subst ha'
  simp [finsuppEqInl]

private lemma memSupportIffConstantCoeffEq [Fact p.Prime] {ι S : Type} [CommRing S] {P : idealMvPowerSeries S fun _ : ι => m + 1}
    (h : constantCoeff P = 0) : HermiteCondition p m 1 P := by
  classical
  intro a ha
  have ha0 : a ≠ 0 := by
    rintro rfl
    rw [mem_support_iff] at ha
    exact ha (by rw [← h, constantCoeff_eq])
  obtain ⟨v, hvImpl⟩ := Finsupp.ne_iff.mp ha0
  have hv' : v ∈ a.support := Finsupp.mem_support_iff.mpr hvImpl
  rw [finsuppEqInl]
  refine le_trans ?_ (Finset.single_le_sum (f := fun v => a v * depInProof_2 p m v.1.2)
    (fun _ _ => Nat.zero_le _) hv')
  exact Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero hvImpl (valuePos_35 v.2).ne')

private lemma aevalXSumMembership {ι κ S : Type} [Fintype κ] [CommRing S] (J : ι → κ → S)
    (v : elimInr fun _ : ι => m + 1) : HermiteCondition p m (depInProof_2 p m v.1.2) (natDegreeNeEval p m J (X v)) := by
  rw [natDegreeNeEval, aeval_X]
  exact sumMembership_6 _ _ fun k _ => zeroLe_2 _ (addGt_23 (S := S) ⟨(k, v.1.2), v.2⟩)

private lemma evalInProof_15 {κ₁ ι S A : Type} [CommRing S] [CommRing A]
    (φ : A →+* idealMvPowerSeries S fun _ : ι => m + 1) (g : elimInr (fun _ : κ₁ => m + 1) → idealMvPowerSeries S fun _ : ι => m + 1)
    (s : ℕ) (hg : ∀ v, HermiteCondition p m (depInProof_2 p m v.1.2 + s) (g v)) {w : ℕ} (hw : 0 < w)
    {P : idealMvPowerSeries A fun _ : κ₁ => m + 1} (hP : HermiteCondition p m w P) : HermiteCondition p m (w + s) (eval₂ φ g P) := by
  classical
  rw [P.as_sum, eval₂_sum]
  refine sumMembership_6 _ _ fun d hd => ?_
  rw [eval₂_monomial]
  refine zeroLe_2 _ ?_
  have hDistBound_9 := hP d hd
  have hd0Impl : d ≠ 0 := by rintro rfl; simp at hDistBound_9; omega
  obtain ⟨v0, hv0Impl⟩ := Finsupp.support_nonempty_iff.mpr hd0Impl
  rw [Finsupp.prod]
  refine hermiteCondition ?_ (sumMemProd_3 d.support (fun v => d v * (depInProof_2 p m v.1.2 + s))
    (fun v => g v ^ d v) fun v _ => succPowSucc_9 (hg v) (d v))
  have h1 : s ≤ ∑ v ∈ d.support, d v * s :=
    le_trans (Nat.le_mul_of_pos_left s (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hv0Impl)))
      (Finset.single_le_sum (f := fun v => d v * s) (fun _ _ => Nat.zero_le _) hv0Impl)
  rw [finsuppEqInl] at hDistBound_9
  simp only [mul_add, Finset.sum_add_distrib]
  omega

end HermiteCondition

section Witt
variable [Fact p.Prime]

private lemma wittVectorIdentity_70 {R : Type} [CommRing R] {a a' : WittVector p R} {j : ℕ}
    (h : ∀ i ≤ j, a.coeff i = a'.coeff i) :
    WittVector.truncate (j + 1) a = WittVector.truncate (j + 1) a' := by
  ext i; simp only [WittVector.coeff_truncate]; exact h i (by omega)

private lemma coeffIdentity_105 {R : Type} [CommRing R] {a a' : WittVector p R} {j : ℕ}
    (h : WittVector.truncate (j + 1) a = WittVector.truncate (j + 1) a') :
    a.coeff j = a'.coeff j := by
  have := congrArg (fun z => TruncatedWittVector.coeff ⟨j, Nat.lt_succ_self j⟩ z) h
  simpa [WittVector.coeff_truncate] using this

private lemma coeffIdentity_109 {R : Type} [CommRing R] (a b : WittVector p R) {j : ℕ}
    (h : ∀ i ≤ j, b.coeff i = 0) : (a - b).coeff j = a.coeff j := by
  apply coeffIdentity_105
  have hb : WittVector.truncate (j + 1) b = WittVector.truncate (j + 1) 0 :=
    wittVectorIdentity_70 fun i hi => by rw [h i hi, WittVector.zero_coeff]
  rw [map_sub, hb, map_zero, sub_zero]

omit [Fact p.Prime] in
private lemma aevalIdentityEqZero {ι S : Type} [CommRing S] (k : ι) {j : ℕ} (hj : j < m + 1) :
    (aevalIdentity p (fun _ : ι => m + 1) S k).coeff j = X ⟨(k, j), hj⟩ := by
  simp [aevalIdentity, WittVector.coeff_mk, show j ≤ m by omega]

private lemma powerSeriesIdentity {ι S : Type} [CommRing S] (x : ι → WittVector p S)
    (f : MvPolynomial ι (WittVector p S)) :
    (eval x f).coeff 0 = eval₂ WittVector.constantCoeff (fun l => (x l).coeff 0) f := by
  change WittVector.constantCoeff (eval₂ (RingHom.id _) x f) = _
  rw [eval₂_comp_left]; rfl

end Witt

section Newton
variable [Fact p.Prime] {Ω : Type} [Field Ω] [CharP Ω p]

omit [Fact p.Prime] in
private lemma constantCoeffEqZero {ι S : Type} [CommRing S] {w : ℕ} (hw : 0 < w)
    {P : idealMvPowerSeries S fun _ : ι => m + 1} (h : HermiteCondition p m w P) : constantCoeff P = 0 := by
  rw [constantCoeff_eq]
  by_contra h'
  have := h 0 (mem_support_iff.mpr h')
  simp at this
  omega

private lemma coeffInProof_18 (pImpl : PrimeCharPCondition_4) {κ : Type} (s : ℕ)
    (a b : WittVector p (idealMvPowerSeries Ω fun _ : κ => m + 1))
    (ha : ∀ j ≤ m, HermiteCondition p m (depInProof_2 p m j + s) (a.coeff j))
    (hb : ∀ j ≤ m, HermiteCondition p m (depInProof_2 p m j + s) (b.coeff j)) (j : ℕ) (hj : j ≤ m) :
    HermiteCondition p m (depInProof_2 p m j + 1 + s) ((a + b).coeff j - a.coeff j - b.coeff j) := by
  classical
  have hj1 : j < m + 1 := by omega
  obtain ⟨h1, h2⟩ := pImpl p m Ω (Fin 2) (Fin 2) 0 fun l k => if l = k then 1 else 0
  have hz : (fun l => WittVector.map (C : Ω →+* idealMvPowerSeries Ω fun _ : Fin 2 => m + 1)
      ((0 : Pt p (Fin 2) Ω) l) + ∑ k, WittVector.teichmuller p
        (C (if l = k then (1 : Ω) else 0)) * aevalIdentity p (fun _ : Fin 2 => m + 1) Ω k) =
      aevalIdentity p (fun _ : Fin 2 => m + 1) Ω := by
    funext l
    rw [Finset.sum_eq_single l]
    · simp
    · intro k _ hk; simp [Ne.symm hk]
    · simp
  rw [hz] at h1
  have h3 : HermiteCondition p m (depInProof_2 p m j + 1)
      ((eval₂ (WittVector.map C) (aevalIdentity p (fun _ : Fin 2 => m + 1) Ω) (X 0 + X 1) -
        WittVector.map C (eval (0 : Pt p (Fin 2) Ω) (X 0 + X 1))).coeff j -
        natDegreeNeEval p m (fun (_ : Unit) k => ∑ l,
          (eval (0 : Pt p (Fin 2) Ω) (pderiv l (X 0 + X 1))).coeff 0 *
            (if l = k then (1 : Ω) else 0)) (X ⟨((), j), hj1⟩)) :=
    h2 _ h1 Unit (fun _ => X 0 + X 1) ⟨((), j), hj1⟩
  have h4 : HermiteCondition p m (depInProof_2 p m j + 1)
      ((aevalIdentity p (fun _ : Fin 2 => m + 1) Ω 0 + aevalIdentity p (fun _ : Fin 2 => m + 1) Ω 1).coeff j -
        (X ⟨(0, j), hj1⟩ + X ⟨(1, j), hj1⟩)) := by
    have hcol : ∀ k : Fin 2, (∑ l, (eval (0 : Pt p (Fin 2) Ω) (pderiv l (X 0 + X 1))).coeff 0 *
        (if l = k then (1 : Ω) else 0)) = 1 := by
      intro k; fin_cases k <;> simp [pderiv_X]
    convert h3 using 2
    · simp
    · rw [natDegreeNeEval]
      refine Eq.symm ((aeval_X _ _).trans ?_)
      simp only [hcol, one_pow, map_one, one_mul, Fin.sum_univ_two]
  set g : elimInr (fun _ : Fin 2 => m + 1) → idealMvPowerSeries Ω fun _ : κ => m + 1 :=
    fun v => if v.1.1 = 0 then a.coeff v.1.2 else b.coeff v.1.2 with hg
  have hgA : ∀ v, HermiteCondition p m (depInProof_2 p m v.1.2 + s) (g v) := fun v => by
    have : v.1.2 < m + 1 := v.2
    simp only [hg]
    split_ifs
    · exact ha _ (by omega)
    · exact hb _ (by omega)
  have h5 := evalInProof_15 C g s hgA (by omega) h4
  have hu : ∀ (k : Fin 2) (c : WittVector p (idealMvPowerSeries Ω fun _ : κ => m + 1)),
      (∀ i (hi : i < m + 1), g ⟨(k, i), hi⟩ = c.coeff i) →
      WittVector.truncate (j + 1) (WittVector.map (eval₂Hom C g)
        (aevalIdentity p (fun _ : Fin 2 => m + 1) Ω k)) = WittVector.truncate (j + 1) c := by
    intro k c hc
    apply wittVectorIdentity_70
    intro i hi
    rw [WittVector.map_coeff, aevalIdentityEqZero k (by omega), coe_eval₂Hom]
    exact (eval₂_X _ _ _).trans (hc i (by omega))
  have hsum : eval₂ C g ((aevalIdentity p (fun _ : Fin 2 => m + 1) Ω 0 +
      aevalIdentity p (fun _ : Fin 2 => m + 1) Ω 1).coeff j) = (a + b).coeff j := by
    rw [← coe_eval₂Hom, ← WittVector.map_coeff]
    apply coeffIdentity_105
    rw [map_add, map_add, map_add, hu 0 a (fun i hi => by simp [hg]),
      hu 1 b (fun i hi => by simp [hg])]
  have e0 : eval₂ C g (X ⟨(0, j), hj1⟩) = a.coeff j := (eval₂_X _ _ _).trans (by simp [hg])
  have e1 : eval₂ C g (X ⟨(1, j), hj1⟩) = b.coeff j := (eval₂_X _ _ _).trans (by simp [hg])
  convert h5 using 1
  simp only [eval₂_sub, eval₂_add, e0, e1, hsum]
  ring

omit [CharP Ω p] in
private lemma powerSeriesIdentity_8 {ι κ : Type} (x : Pt p ι Ω)
    (x' : Pt p ι (idealMvPowerSeries Ω fun _ : κ => m + 1))
    (hx : ∀ l, constantCoeff ((x' l).coeff 0) = (x l).coeff 0)
    (f : MvPolynomial ι (WittVector p Ω)) :
    constantCoeff ((eval x' (f.map (WittVector.map C))).coeff 0) = (eval x f).coeff 0 := by
  rw [powerSeriesIdentity, powerSeriesIdentity, eval₂_map, eval₂_comp_left]
  congr 1
  · exact RingHom.ext fun a => by simp [WittVector.map_coeff]
  · funext l; simp [hx]

omit [CharP Ω p] in
private lemma constantCoeffEqCoeff_3 {ι κ : Type} [Fintype κ] {x : Pt p ι Ω} {J : ι → κ → Ω}
    {x' : Pt p ι (idealMvPowerSeries Ω fun _ : κ => m + 1)} (h : CharZeroIntermediateFieldCondition_2 p m x J x') (l : ι) :
    constantCoeff ((x' l).coeff 0) = (x l).coeff 0 := by
  have h0 : HermiteCondition p m (depInProof_2 p m 0 + 1)
      ((x' l - WittVector.map C (x l)).coeff 0 - natDegreeNeEval p m J (X ⟨(l, 0), Nat.succ_pos m⟩)) :=
    h ⟨(l, 0), Nat.succ_pos m⟩
  have e0 := constantCoeffEqZero (by omega) h0
  have e1 := constantCoeffEqZero (valuePos_35 (p := p) (m := m) (j := 0) (Nat.succ_pos m))
    (aevalXSumMembership (S := Ω) J ⟨(l, 0), Nat.succ_pos m⟩)
  have e2 : (x' l - WittVector.map C (x l)).coeff 0 = (x' l).coeff 0 - C ((x l).coeff 0) := by
    simpa [WittVector.map_coeff] using
      map_sub WittVector.constantCoeff (x' l) (WittVector.map C (x l))
  rw [map_sub, e1, sub_zero, e2, map_sub, constantCoeff_C] at e0
  exact sub_eq_zero.mp e0

private lemma idealOfVarsIdentity {ι F : Type} [Fintype ι] [DecidableEq ι] [Field F] (T : Finset ι)
    (D : ι → ι → F)
    (h : ∀ v : ι → F, (∀ l ∈ T, v l = 0) → (∀ i ∉ T, ∑ l, v l * D i l = 0) → v = 0) :
    ∃ M : ι → ι → F, (∀ l k, k ∈ T → M l k = 0) ∧
      ∀ i ∉ T, ∀ k ∉ T, ∑ l, D i l * M l k = if i = k then 1 else 0 := by
  classical
  let A : Matrix ι ι F := Matrix.of fun i l => if i ∈ T then (if i = l then 1 else 0) else D i l
  have hinj : Function.Injective A.mulVecLin := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro v hvImpl
    have hv' : ∀ i, (A.mulVec v) i = 0 := fun i => congrFun hvImpl i
    apply h v
    · intro l hl; have := hv' l; simpa [A, Matrix.mulVec, dotProduct, hl] using this
    · intro i hi; have := hv' i; simpa [A, Matrix.mulVec, dotProduct, hi, mul_comm] using this
  have hsurj := LinearMap.injective_iff_surjective.mp hinj
  choose w hw using fun k : ι => hsurj (fun i => if i = k then (1 : F) else 0)
  refine ⟨fun l k => if k ∈ T then 0 else w k l, fun l k hk => by simp [hk],
    fun i hi k hk => ?_⟩
  have := congrFun (hw k) i
  simpa [A, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, hi, hk] using this

end Newton

section Step
variable [Fact p.Prime] {Ω : Type} [Field Ω] [CharP Ω p]

private lemma evalBoundInProof_10 (pImpl : PrimeCharPCondition_4) {ι κ : Type} [Fintype ι] [Fintype κ] (T : Finset ι)
    (ρ : ι → MvPolynomial ι (WittVector p Ω)) (x : Pt p ι Ω) (J : ι → κ → Ω)
    (hz : ∀ i ∉ T, rowInProof (m + 1) (eval x (ρ i)) 0)
    (hJImpl : ∀ i ∉ T, ∀ k, ∑ l, (eval x (pderiv l (ρ i))).coeff 0 * J l k = 0) :
    ∃ x' : Pt p ι (idealMvPowerSeries Ω fun _ : κ => m + 1), CharZeroIntermediateFieldCondition_2 p m x J x' ∧ ∀ i ∉ T, ∀ j ≤ m,
      HermiteCondition p m (depInProof_2 p m j + 1) ((eval₂ (WittVector.map C) x' (ρ i)).coeff j) := by
  obtain ⟨h1, h2⟩ := pImpl p m Ω ι κ x J
  refine ⟨_, h1, fun i hi j hj => ?_⟩
  have hj1 : j < m + 1 := by omega
  have h : HermiteCondition p m (depInProof_2 p m j + 1)
      ((eval₂ (WittVector.map C) _ (ρ i) - WittVector.map C (eval x (ρ i))).coeff j -
        natDegreeNeEval p m (fun i k => ∑ l, (eval x (pderiv l (ρ i))).coeff 0 * J l k)
          (X ⟨(i, j), hj1⟩)) := h2 _ h1 ι ρ ⟨(i, j), hj1⟩
  have hp0 : p ^ j ≠ 0 := pow_ne_zero _ (Fact.out : p.Prime).ne_zero
  have hlinImpl : natDegreeNeEval p m (fun i k => ∑ l, (eval x (pderiv l (ρ i))).coeff 0 * J l k)
      (X ⟨(i, j), hj1⟩) = 0 := by
    rw [natDegreeNeEval]
    refine (aeval_X _ _).trans ?_
    simp [hJImpl i hi, zero_pow hp0]
  rw [hlinImpl, sub_zero, coeffIdentity_109] at h
  · exact h
  · intro i' hi'
    rw [WittVector.map_coeff, hz i hi i' (by omega), WittVector.zero_coeff, map_zero]

private lemma xLeEval (pImpl : PrimeCharPCondition_4) {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (T : Finset ι) (ρ : ι → MvPolynomial ι (WittVector p Ω)) (x : Pt p ι Ω) (J : ι → κ → Ω)
    (M : ι → ι → Ω) (hLogLePow_14 : ∀ l k, k ∈ T → M l k = 0)
    (hM : ∀ i ∉ T, ∀ k ∉ T,
      ∑ l, (eval x (pderiv l (ρ i))).coeff 0 * M l k = if i = k then 1 else 0)
    (s : ℕ) (hs : 1 ≤ s) (x' : Pt p ι (idealMvPowerSeries Ω fun _ : κ => m + 1)) (hx' : CharZeroIntermediateFieldCondition_2 p m x J x')
    (hE : ∀ i ∉ T, ∀ j ≤ m,
      HermiteCondition p m (depInProof_2 p m j + s) ((eval₂ (WittVector.map C) x' (ρ i)).coeff j)) :
    ∃ x'' : Pt p ι (idealMvPowerSeries Ω fun _ : κ => m + 1), CharZeroIntermediateFieldCondition_2 p m x J x'' ∧ ∀ i ∉ T, ∀ j ≤ m,
      HermiteCondition p m (depInProof_2 p m j + (s + 1))
        ((eval₂ (WittVector.map C) x'' (ρ i)).coeff j) := by
  set E : ι → WittVector p (idealMvPowerSeries Ω fun _ : κ => m + 1) :=
    fun i => eval₂ (WittVector.map C) x' (ρ i) with hBallIdentity_2
  have hEImpl : ∀ i ∉ T, ∀ j ≤ m, HermiteCondition p m (depInProof_2 p m j + s) ((E i).coeff j) := hE
  set c : elimInr (fun _ : ι => m + 1) → idealMvPowerSeries Ω fun _ : κ => m + 1 :=
    fun v => if v.1.1 ∈ T then 0 else -(E v.1.1).coeff v.1.2 with hc
  have hCNotMemAdjoin : ∀ v, HermiteCondition p m (depInProof_2 p m v.1.2 + s) (c v) := by
    intro v
    have hvImpl : v.1.2 < m + 1 := v.2
    simp only [hc]
    split_ifs with h
    · exact hermiteConditionGtAdd _
    · exact supportNeg (hEImpl _ h _ (by omega))
  have hMatrixNeHA : ∀ k j (hj1 : j < m + 1), HermiteCondition p m (depInProof_2 p m j + s) (c ⟨(k, j), hj1⟩) :=
    fun k j hj1 => hCNotMemAdjoin _
  set σ : (idealMvPowerSeries (idealMvPowerSeries Ω fun _ : κ => m + 1) fun _ : ι => m + 1) →+* idealMvPowerSeries Ω fun _ : κ => m + 1 :=
    eval₂Hom (RingHom.id _) c with hσ
  have hMulEqSubMem : ∀ {w : ℕ} (_ : 0 < w) {P : idealMvPowerSeries (idealMvPowerSeries Ω fun _ : κ => m + 1) fun _ : ι => m + 1},
      HermiteCondition p m w P → HermiteCondition p m (w + s) (σ P) :=
    fun hw _ hP => evalInProof_15 (RingHom.id _) c s hCNotMemAdjoin hw hP
  have bijOnInProof_6 : ∀ y : WittVector p (idealMvPowerSeries Ω fun _ : κ => m + 1),
      WittVector.map σ (WittVector.map C y) = y := fun y =>
    WittVector.ext fun n => by simp [WittVector.map_coeff, hσ]
  have hAddGt_3 : ∀ (K : ι → ι → idealMvPowerSeries Ω fun _ : κ => m + 1) (l : ι) (j : ℕ) (hj : j < m + 1),
      σ (natDegreeNeEval p m K (X ⟨(l, j), hj⟩)) = ∑ k, K l k ^ p ^ j * c ⟨(k, j), hj⟩ := by
    intro K l j hj
    rw [natDegreeNeEval]
    refine (congrArg σ (aeval_X _ _)).trans ?_
    simp only [hσ, map_sum, map_mul, coe_eval₂Hom, eval₂_C, RingHom.id_apply]
    exact Finset.sum_congr rfl fun k _ => congrArg _ (eval₂_X _ _ _)
  set J' : ι → ι → idealMvPowerSeries Ω fun _ : κ => m + 1 := fun l k => C (M l k) with hJ'
  set algebraicNumbers_3 : ι → MvPolynomial ι (WittVector p (idealMvPowerSeries Ω fun _ : κ => m + 1)) :=
    fun i => (ρ i).map (WittVector.map C) with hRStrictBound
  obtain ⟨h3, hY⟩ := pImpl p m (idealMvPowerSeries Ω fun _ : κ => m + 1) ι ι x' J'
  set powBoundInProof_2 : Pt p ι (idealMvPowerSeries (idealMvPowerSeries Ω fun _ : κ => m + 1) fun _ : ι => m + 1) :=
    fun l => WittVector.map C (x' l) + ∑ k, WittVector.teichmuller p (C (J' l k)) *
      aevalIdentity p (fun _ : ι => m + 1) (idealMvPowerSeries Ω fun _ : κ => m + 1) k with hx3
  set G : ι → ι → idealMvPowerSeries Ω fun _ : κ => m + 1 :=
    fun i k => ∑ l, (eval x' (pderiv l (algebraicNumbers_3 i))).coeff 0 * J' l k with hG
  have hY' : CharZeroIntermediateFieldCondition_2 p m (fun i => eval x' (algebraicNumbers_3 i)) G
      (fun i => eval₂ (WittVector.map C) powBoundInProof_2 (algebraicNumbers_3 i)) := hY powBoundInProof_2 h3 ι algebraicNumbers_3
  have hx0 := constantCoeffEqCoeff_3 hx'
  refine ⟨fun l => WittVector.map σ (powBoundInProof_2 l), ?_, ?_⟩
  ·
    have hδ : ∀ l, ∀ j ≤ m,
        HermiteCondition p m (depInProof_2 p m j + s) ((WittVector.map σ (powBoundInProof_2 l) - x' l).coeff j) := by
      intro l j hj
      have hj1 : j < m + 1 := by omega
      have h : HermiteCondition p m (depInProof_2 p m j + 1)
          ((powBoundInProof_2 l - WittVector.map C (x' l)).coeff j - natDegreeNeEval p m J' (X ⟨(l, j), hj1⟩)) :=
        h3 ⟨(l, j), hj1⟩
      have e1 : (WittVector.map σ (powBoundInProof_2 l) - x' l).coeff j =
          σ ((powBoundInProof_2 l - WittVector.map C (x' l)).coeff j - natDegreeNeEval p m J' (X ⟨(l, j), hj1⟩)) +
            σ (natDegreeNeEval p m J' (X ⟨(l, j), hj1⟩)) := by
        rw [← map_add, sub_add_cancel, ← WittVector.map_coeff, map_sub, bijOnInProof_6]
      rw [e1, hAddGt_3]
      refine memUnionSupportAdd (hermiteCondition (by omega) (hMulEqSubMem (by omega) h)) ?_
      exact sumMembership_6 _ _ fun k _ => zeroLe_2 _ (hMatrixNeHA _ _ _)
    intro v
    obtain ⟨⟨l, j⟩, hj1⟩ := v
    have hCardEqMulLeMul_2 : j < m + 1 := hj1
    have hj : j ≤ m := by omega
    change HermiteCondition p m (depInProof_2 p m j + 1)
      ((WittVector.map σ (powBoundInProof_2 l) - WittVector.map C (x l)).coeff j -
        natDegreeNeEval p m J (X ⟨(l, j), hj1⟩))
    have ha : ∀ j ≤ m, HermiteCondition p m (depInProof_2 p m j + 0)
        ((x' l - WittVector.map C (x l)).coeff j) := fun j hj => by
      have hj2 : j < m + 1 := by omega
      have h : HermiteCondition p m (depInProof_2 p m j + 1)
          ((x' l - WittVector.map C (x l)).coeff j - natDegreeNeEval p m J (X ⟨(l, j), hj2⟩)) :=
        hx' ⟨(l, j), hj2⟩
      have h' : HermiteCondition p m (depInProof_2 p m j) (natDegreeNeEval p m J (X ⟨(l, j), hj2⟩)) := aevalXSumMembership J _
      simpa using memUnionSupportAdd (hermiteCondition (by omega) h) h'
    have hsum := coeffInProof_18 pImpl 0 (x' l - WittVector.map C (x l))
      (WittVector.map σ (powBoundInProof_2 l) - x' l) ha (fun j hj => hermiteCondition (by omega) (hδ l j hj)) j hj
    have e2 : WittVector.map σ (powBoundInProof_2 l) - WittVector.map C (x l) =
        (x' l - WittVector.map C (x l)) + (WittVector.map σ (powBoundInProof_2 l) - x' l) := by ring
    have h : HermiteCondition p m (depInProof_2 p m j + 1)
        ((x' l - WittVector.map C (x l)).coeff j - natDegreeNeEval p m J (X ⟨(l, j), hj1⟩)) :=
      hx' ⟨(l, j), hj1⟩
    rw [e2]
    have e3Impl : ((x' l - WittVector.map C (x l)) + (WittVector.map σ (powBoundInProof_2 l) - x' l)).coeff j -
        natDegreeNeEval p m J (X ⟨(l, j), hj1⟩) =
        ((((x' l - WittVector.map C (x l)) + (WittVector.map σ (powBoundInProof_2 l) - x' l)).coeff j -
          (x' l - WittVector.map C (x l)).coeff j - (WittVector.map σ (powBoundInProof_2 l) - x' l).coeff j) +
          ((x' l - WittVector.map C (x l)).coeff j - natDegreeNeEval p m J (X ⟨(l, j), hj1⟩))) +
          (WittVector.map σ (powBoundInProof_2 l) - x' l).coeff j := by ring
    rw [e3Impl]
    exact memUnionSupportAdd (memUnionSupportAdd (by simpa using hsum) h) (hermiteCondition (by omega) (hδ l j hj))
  ·
    intro i hi
    have hring : ((WittVector.map σ).comp (WittVector.map C)).comp
        (WittVector.map (C : Ω →+* idealMvPowerSeries Ω fun _ : κ => m + 1)) = WittVector.map C :=
      RingHom.ext fun (a : WittVector p Ω) => WittVector.ext fun n => by
        simp [WittVector.map_coeff, hσ]
    have hvalImpl : eval₂ (WittVector.map C) (fun l => WittVector.map σ (powBoundInProof_2 l)) (ρ i) =
        WittVector.map σ (eval₂ (WittVector.map C) powBoundInProof_2 (algebraicNumbers_3 i)) := by
      rw [eval₂_comp_left, hRStrictBound]
      simp only
      rw [eval₂_map, hring]
      rfl
    set Y := eval₂ (WittVector.map C) powBoundInProof_2 (algebraicNumbers_3 i) with hAlgebraMapEqAeval
    have hEi : eval x' (algebraicNumbers_3 i) = E i := by simp only [hRStrictBound, hBallIdentity_2]; rw [eval_map]
    have hcc : ∀ k, constantCoeff (G i k) = if k ∈ T then 0 else if i = k then 1 else 0 := by
      intro k
      have hD : ∀ l, constantCoeff ((eval x' (pderiv l (algebraicNumbers_3 i))).coeff 0) =
          (eval x (pderiv l (ρ i))).coeff 0 := by
        intro l
        simp only [hRStrictBound]
        rw [pderiv_map]
        exact powerSeriesIdentity_8 x x' hx0 _
      simp only [hG, hJ', map_sum, map_mul, constantCoeff_C, hD]
      by_cases hk : k ∈ T
      · simp [hk, hLogLePow_14 _ _ hk]
      · simpa [hk] using hM i hi k hk
    have hd : ∀ j (hj1 : j < m + 1), HermiteCondition p m (depInProof_2 p m j + (s + 1))
        ((E i).coeff j + (WittVector.map σ Y - E i).coeff j) := by
      intro j hj1
      have hp0 : p ^ j ≠ 0 := pow_ne_zero _ (Fact.out : p.Prime).ne_zero
      have h : HermiteCondition p m (depInProof_2 p m j + 1)
          ((Y - WittVector.map C (eval x' (algebraicNumbers_3 i))).coeff j - natDegreeNeEval p m G (X ⟨(i, j), hj1⟩)) :=
        hY' ⟨(i, j), hj1⟩
      rw [hEi] at h
      have e1 : (WittVector.map σ Y - E i).coeff j =
          σ ((Y - WittVector.map C (E i)).coeff j - natDegreeNeEval p m G (X ⟨(i, j), hj1⟩)) +
            σ (natDegreeNeEval p m G (X ⟨(i, j), hj1⟩)) := by
        rw [← map_add, sub_add_cancel, ← WittVector.map_coeff, map_sub, bijOnInProof_6]
      have hMvPolynomialEqZero : ∀ k, G i k ^ p ^ j = C (constantCoeff (G i k)) ^ p ^ j +
          (G i k - C (constantCoeff (G i k))) ^ p ^ j := by
        intro k; rw [← add_pow_char_pow]; congr 1; ring
      have hOneBound_24 : ∑ k, C (constantCoeff (G i k)) ^ p ^ j * c ⟨(k, j), hj1⟩ =
          -(E i).coeff j := by
        rw [Finset.sum_eq_single i]
        · rw [hcc]; simp [hi, hc]
        · intro k _ hk
          rw [hcc]
          by_cases hkT : k ∈ T
          · simp [hkT, hc]
          · simp [hkT, Ne.symm hk, zero_pow hp0]
        · intro h'; exact absurd (Finset.mem_univ i) h'
      have hOneBound_31 : HermiteCondition p m (depInProof_2 p m j + (s + 1))
          (∑ k, (G i k - C (constantCoeff (G i k))) ^ p ^ j * c ⟨(k, j), hj1⟩) := by
        refine sumMembership_6 _ _ fun k _ => ?_
        have hn : HermiteCondition p m 1 (G i k - C (constantCoeff (G i k))) := memSupportIffConstantCoeffEq (by simp)
        obtain ⟨e, he⟩ : ∃ e, p ^ j = e + 1 :=
          ⟨p ^ j - 1, by have := Nat.pos_of_ne_zero hp0; omega⟩
        have hpowImpl : HermiteCondition p m 1 ((G i k - C (constantCoeff (G i k))) ^ p ^ j) := by
          rw [he, pow_succ]; exact zeroLe_2 _ hn
        exact hermiteCondition (by omega) (memAddSupportMul hpowImpl (hMatrixNeHA k j hj1))
      have e3Impl : ∑ k, G i k ^ p ^ j * c ⟨(k, j), hj1⟩ = -(E i).coeff j +
          ∑ k, (G i k - C (constantCoeff (G i k))) ^ p ^ j * c ⟨(k, j), hj1⟩ := by
        rw [← hOneBound_24, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun k _ => by rw [hMvPolynomialEqZero, add_mul]
      rw [e1, hAddGt_3, e3Impl]
      have hQ := hermiteCondition
        (show depInProof_2 p m j + (s + 1) ≤ depInProof_2 p m j + 1 + s by omega) (hMulEqSubMem (by omega) h)
      convert memUnionSupportAdd hQ hOneBound_31 using 1
      ring
    intro j hj
    have hj1 : j < m + 1 := by omega
    have hdA : ∀ j ≤ m, HermiteCondition p m (depInProof_2 p m j + s)
        ((WittVector.map σ Y - E i).coeff j) := fun j hj => by
      have := subEqAddNegSupportNeg (hermiteCondition (by omega) (hd j (by omega))) (hEImpl i hi j hj)
      simpa using this
    have hcar := coeffInProof_18 pImpl s (E i) (WittVector.map σ Y - E i) (hEImpl i hi) hdA j hj
    rw [hvalImpl]
    have e5 : WittVector.map σ Y = E i + (WittVector.map σ Y - E i) := by ring
    rw [e5]
    convert memUnionSupportAdd (hermiteCondition (by omega) hcar) (hd j hj1) using 1
    ring

end Step

theorem aevalCoeff_2 : ArithmeticCondition_51 := by
  intro pImpl p _ m t Ω ι κ _ _ _ _ T ρ x J hz hEt hJImpl
  classical
  have hD : ∀ i l, aeval (fun l => (x l).coeff 0)
      (pderiv l ((ρ i).map WittVector.constantCoeff)) = (eval x (pderiv l (ρ i))).coeff 0 := by
    intro i l
    rw [pderiv_map, powerSeriesIdentity, aeval_def, eval₂_map, Algebra.algebraMap_self,
      RingHom.id_comp]
  obtain ⟨M, hLogLePow_14, hM⟩ := idealOfVarsIdentity T (fun i l => (eval x (pderiv l (ρ i))).coeff 0)
    fun v hvT hvImpl => hEt.2 v hvT fun i hi => by simpa only [hD] using hvImpl i hi
  have key : ∀ s, 1 ≤ s → ∃ x' : Pt p ι (idealMvPowerSeries Ω fun _ : κ => m + 1), CharZeroIntermediateFieldCondition_2 p m x J x' ∧
      ∀ i ∉ T, ∀ j ≤ m, HermiteCondition p m (depInProof_2 p m j + s)
        ((eval₂ (WittVector.map C) x' (ρ i)).coeff j) := by
    intro s hs
    induction s, hs using Nat.le_induction with
    | base => exact evalBoundInProof_10 pImpl T ρ x J hz hJImpl
    | succ s hs ih =>
      obtain ⟨x', h1, h2⟩ := ih
      exact xLeEval pImpl T ρ x J M hLogLePow_14 hM s hs x' h1 h2
  obtain ⟨x', h1, h2⟩ := key (t + 1) (by omega)
  exact ⟨x', h1, fun i hi j hj => hermiteCondition (by omega) (h2 i hi j hj)⟩

end Arithmetic.V.GrowthSteps
