import P.PadicFrobeniusMethod.WeightSupportedMatrices.TwoMatchScalars
set_option autoImplicit false
noncomputable section
namespace PureShimura.ChevalleyGroups.Decompositions
open Matrix PureShimura.L
open SubgroupZModCondition (SingleSubmoduleSpanCoprimeData)
variable {n l : ℕ} {H : SingleSubmoduleSpanCoprimeData n l} {R : Type} [CommRing R] {Λ : LtImpl l} {A : Subring R} {Ψ toAffinePoint_50 : Set (Fin l → ℤ)}
variable {i j : Fin n} {m : ℤ} {ν μ : Fin l → ℤ} {g g' : FlipCondition n R}

variable (H R) in
structure StdIsUnitSepKaData : Prop extends TwoFamGenSymData H R where
  hasFDerivAtIdentity : Std H
  arithmeticActionIdentity_3 : ∀ i j, H.wt i ≠ 0 → H.wt i + H.wt j = 0 → ∃ m ν, EvalDistinctExpSymCondition H i j m ν ∧ IsUnit (m : R)
  sep : ∀ a b k, H.wt a k - H.wt b k ≠ 0 → IsUnit ((H.wt a k - H.wt b k : ℤ) : R)
  str : ∀ i a b, H.L.c i a b ≠ 0 → IsUnit ((H.L.c i a b : ℤ) : R)
theorem existsIsUnitFactorial_3 (σ : Std H) : ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (R : Type) [CommRing R], IsUnit (c.factorial : R) → StdIsUnitSepKaData H R := by
  choose m ν hc using fun p : {p : Fin n × Fin n // H.wt p.1 ≠ 0 ∧ H.wt p.1 + H.wt p.2 = 0} => σ.arithmeticActionIdentity_3 p.2.1 p.2.2
  obtain ⟨c1, h1⟩ := Finite.exists_le fun p => (m p).natAbs
  obtain ⟨c2, h2⟩ := Finite.exists_le fun p : Fin n × Fin n × Fin l => (H.wt p.1 p.2.2 - H.wt p.2.1 p.2.2).natAbs
  obtain ⟨c3Impl, h3⟩ := Finite.exists_le fun p : Fin n × Fin n × Fin n => (H.L.c p.1 p.2.1 p.2.2).natAbs
  exact ⟨(PureShimura.isKillingDistinct H.L ℤ).det.natAbs + 3 + c1 + c2 + c3Impl, fun c hk R _ h => ⟨σ.valuationLtOne (by omega) h, σ,
    fun i j a b => ⟨_, _, hc ⟨(i, j), a, b⟩, isUnitIdentity h (hc _).ne ((h1 _).trans (by omega))⟩,
    fun a b k e => isUnitIdentity h e ((h2 (a, b, k)).trans (by omega)), fun i a b e => isUnitIdentity h e ((h3 (i, a, b)).trans (by omega))⟩⟩
theorem StdIsUnitSepKaData.map (γ : StdIsUnitSepKaData H R) {R' : Type} [CommRing R'] (φ : R →+* R') : StdIsUnitSepKaData H R' := by
  have k : ∀ {z : ℤ}, IsUnit (z : R) → IsUnit (z : R') := fun h => by simpa using h.map φ
  refine ⟨⟨map_ofNat φ 2 ▸ γ.two.map φ, map_ofNat φ 3 ▸ γ.three.map φ, ?_, fun i hi => ?_⟩, γ.hasFDerivAtIdentity,
    fun i j a b => let ⟨m, ν, c, d⟩ := γ.arithmeticActionIdentity_3 i j a b; ⟨m, ν, c, k d⟩, fun a b s e => k (γ.sep a b s e), fun a b s e => k (γ.str a b s e)⟩
  · rw [detIdentity_10]; exact k (detIdentity_10 (H := H) (R := R) ▸ γ.isKillingDistinct)
  · have := congrArg (Int.castRingHom R').mapMatrix (γ.hasFDerivAtIdentity.expIdentity i hi)
    rw [map_pow, map_zero, show ad H.L ℤ (Pi.single i 1) = _ from derivativeEqCoeff i] at this
    rw [derivativeEqCoeff]; exact this
theorem topInProof (σ : Std H) (i) : ∃ j, H.wt i + H.wt j = 0 := (σ.topInProof i).imp fun _ h => h.1
theorem eqNegOfAddEqZeroRightNegDotProductEq (e : H.wt i + H.wt j = 0) (ν) : H.wt j ⬝ᵥ ν = -(H.wt i ⬝ᵥ ν) := by rw [eq_neg_of_add_eq_zero_right e, neg_dotProduct]
theorem topMemRangeBound_2 (e : H.wt i + H.wt j = 0) (h : H.wt i ∈ Λ) : H.wt j ∈ Λ := by rw [eq_neg_of_add_eq_zero_right e]; exact neg_mem h
theorem valueNeZero_30 (e : H.wt i + H.wt j = 0) (h : H.wt i ≠ 0) : H.wt j ≠ 0 := fun a => h (by simpa [a] using e)
theorem valueNeZero_39 (h : H.wt i ⬝ᵥ ν ≠ 0) : H.wt i ≠ 0 := fun a => h (by rw [a, zero_dotProduct])
theorem transitionMapImpl (c : EvalDistinctExpSymCondition H i j m ν) {a} (h : 0 < H.wt a ⬝ᵥ ν) : ∃ b, H.L.c i a b ≠ 0 := by
  by_contra! e
  have := congrFun (congrFun c.colIdentity a) a
  have z : ∀ b, H.L.c i b a = 0 := fun b => by_contra fun f => by
    have := (c.valuationLePow b).2; rw [H.grImpl _ _ _ f, add_dotProduct, c.two] at this; omega
  rw [Matrix.smul_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply, diagonal_apply_eq] at this
  simp [e, z, c.ne, h.ne'] at this
theorem mid (c : EvalDistinctExpSymCondition H i j m ν) : ∃ a, H.L.c i a j ≠ 0 := by
  by_contra! e
  have := congrFun (congrFun c.colIdentity i) i
  rw [H.L.jac, Finset.sum_eq_zero fun k _ => by rw [e, zero_smul], Matrix.smul_apply, Matrix.smul_apply, diagonal_apply_eq,
    c.two] at this
  simp [c.ne] at this
theorem aIdentity_34 (hi : H.wt i = 0) {a b} (h : H.L.c i a b ≠ 0) : a = b ∧ H.wt a ≠ 0 := by
  have k : ∀ {i a b}, H.wt i = 0 → H.L.c i a b ≠ 0 → a = b := fun {i a b} hi h => by_contra fun e => h (by
    obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.1 (H.isCartanSubalgebraInProof i b hi)
    simpa [derivativeEqCoeff, e, eq_comm] using congrFun ht a)
  obtain rfl := k hi h
  refine ⟨rfl, fun e => ?_⟩
  obtain rfl := k e (a := a) (b := i) fun f => h (by rw [H.L.alt, f, neg_zero])
  have := H.L.alt a a a
  omega
theorem singleEqZero (i) : ad H.L R (Pi.single i 1) *ᵥ Pi.single i 1 = 0 := funext fun a => by
  have := H.L.alt i i a
  simp [derivativeEqCoeff, show H.L.c i a i = 0 by omega]
theorem scalarColumnImage (h : ∀ a, a ≠ i → g a j = 0) : g *ᵥ Pi.single j 1 = g i j • (Pi.single i 1 : MatrixMvPolynomialCondition n R) := funext fun a => by
  by_cases e : a = i
  · simp [e]
  · simp [e, h a e]
theorem diagonalEqSingle (d : Fin n → R) (i) : diagonal d *ᵥ Pi.single i 1 = d i • (Pi.single i 1 : MatrixMvPolynomialCondition n R) := by
  rw [scalarColumnImage (g := diagonal d) (i := i) fun a h => diagonal_apply_ne _ h, diagonal_apply_eq]

def subMemSubmodule (u : Fin l → Rˣ) (v : Fin l → ℤ) : Rˣ := ∏ k, u k ^ v k
variable {u : Fin l → Rˣ}
theorem addEqMul_4 (u : Fin l → Rˣ) (v w) : subMemSubmodule u (v + w) = subMemSubmodule u v * subMemSubmodule u w := by simp [subMemSubmodule, _root_.zpow_add, Finset.prod_mul_distrib]
theorem oneIdentity_16 (u : Fin l → Rˣ) : subMemSubmodule u 0 = 1 := by simp [subMemSubmodule]
theorem mulIdentity_225 (u u' : Fin l → Rˣ) (v) : subMemSubmodule (u * u') v = subMemSubmodule u v * subMemSubmodule u' v := by simp [subMemSubmodule, mul_zpow, Finset.prod_mul_distrib]
theorem singleIdentity_13 (u : Fin l → Rˣ) (k) : subMemSubmodule u (Pi.single k 1) = u k := by
  rw [subMemSubmodule, Finset.prod_eq_single k (fun b _ h => by simp [h]) (by simp)]; simp
theorem sMembership_2 {S : Subgroup Rˣ} (h : ∀ k, u k ∈ S) (v) : subMemSubmodule u v ∈ S := prod_mem fun k _ => zpow_mem (h k) _
theorem powIdentity_27 (ν v : Fin l → ℤ) (w : Rˣ) : subMemSubmodule (fun k => w ^ ν k) v = w ^ (v ⬝ᵥ ν) := by
  have : ∀ (s : Finset (Fin l)) (f : Fin l → ℤ), w ^ (∑ k ∈ s, f k) = ∏ k ∈ s, w ^ f k := fun s f => by
    induction s using Finset.cons_induction with
    | empty => simp
    | cons a s h ih => rw [Finset.sum_cons, Finset.prod_cons, _root_.zpow_add, ih]
  simp only [subMemSubmodule, dotProduct, this, ← _root_.zpow_mul, mul_comm]
variable (H) in
def logBound_4 (u : Fin l → Rˣ) : FlipCondition n R := diagonal fun a => (subMemSubmodule u (H.wt a) : R)
theorem logBoundIdentity (u u' : Fin l → Rˣ) : logBound_4 H u * logBound_4 H u' = logBound_4 H (u * u') := by simp [logBound_4, mulIdentity_225]
theorem oneIdentity_18 : logBound_4 H (1 : Fin l → Rˣ) = 1 := by simp [logBound_4, subMemSubmodule]
theorem logBoundEqOne (u : Fin l → Rˣ) : logBound_4 H u * logBound_4 H u⁻¹ = 1 := by rw [logBoundIdentity, mul_inv_cancel, oneIdentity_18]
theorem logBoundIdentity_2 (ν) (w : Rˣ) : H.finrankEqSubmodule ν w = logBound_4 H fun k => w ^ ν k := by simp only [SingleSubmoduleSpanCoprimeData.finrankEqSubmodule, logBound_4, powIdentity_27]
theorem coeffIff : g ∈ T H A ↔ ∃ u : Fin l → Rˣ, (∀ k, u k ∈ A.toSubmonoid.units) ∧ g = logBound_4 H u := by
  refine ⟨fun h => ?_, ?_⟩
  · unfold T at h
    induction h using Submonoid.closure_induction with
    | mem _ h =>
      obtain ⟨ν, w, a, b, rfl⟩ := h
      exact ⟨_, fun k => zpow_mem (show w ∈ A.toSubmonoid.units from ⟨a, b⟩) _, logBoundIdentity_2 ν w⟩
    | one => exact ⟨1, fun _ => one_mem _, oneIdentity_18.symm⟩
    | mul _ _ _ _ a b =>
      obtain ⟨u, a, rfl⟩ := a
      obtain ⟨v, b, rfl⟩ := b
      exact ⟨u * v, fun k => mul_mem (a k) (b k), logBoundIdentity u v⟩
  · rintro ⟨u, h, rfl⟩
    have : ∀ s : Finset (Fin l), (diagonal fun a => ((∏ k ∈ s, u k ^ H.wt a k : Rˣ) : R)) ∈ T H A := fun s => by
      induction s using Finset.cons_induction with
      | empty => simpa using one_mem _
      | cons k s _ ih =>
        have m : H.finrankEqSubmodule (Pi.single k 1) (u k) ∈ T H A := Submonoid.subset_closure ⟨Pi.single k 1, u k, (h k).1, (h k).2, rfl⟩
        convert mul_mem m ih using 1
        simp only [SingleSubmoduleSpanCoprimeData.finrankEqSubmodule, diagonal_mul_diagonal, Finset.prod_cons, Units.val_mul, dotProduct_single, mul_one]
    exact this _
theorem logBoundMemSubring (u : Fin l → Rˣ) : logBound_4 H u ∈ T H (⊤ : Subring R) := coeffIff.2 ⟨u, fun _ => ⟨trivial, trivial⟩, rfl⟩
theorem logBoundEqSingle (u : Fin l → Rˣ) (i) : logBound_4 H u * ad H.L R (Pi.single i 1) = (subMemSubmodule u (H.wt i) : R) • (ad H.L R (Pi.single i 1) * logBound_4 H u) := by
  rw [derivativeEqCoeff]; ext a b
  by_cases e : H.L.c i a b = 0
  · simp [logBound_4, e]
  · simp only [logBound_4, diagonal_mul, mul_diagonal, Matrix.smul_apply, H.grImpl _ _ _ e, addEqMul_4, Units.val_mul, smul_eq_mul]; ring
theorem logBoundIdentity_5 (u : Fin l → Rˣ) (i) (a : R) : logBound_4 H u * x H i a = x H i (subMemSubmodule u (H.wt i) * a) * logBound_4 H u := mulIdentity_286 (logBoundEqSingle u i) a
theorem logBoundIdentity_6 (u : Fin l → Rˣ) (i) (a : R) : x H i a * logBound_4 H u = logBound_4 H u * x H i ((subMemSubmodule u (H.wt i))⁻¹.1 * a) := by
  rw [logBoundIdentity_5, Units.mul_inv_cancel_left]
theorem logBound_51 (u : Fin l → Rˣ) : MvPolynomialIsHomogeneousCondition H.L (logBound_4 H u) := aevalInProof_4 fun i => by
  rw [logBoundEqSingle, logBound_4, diagonalEqSingle, matrixMapSmulEq, smul_mul_assoc]

theorem submonoidSubsetClosureMem_2 {a : R} (h : H.wt i ≠ 0) (h' : H.wt i ∈ Ψ) (ha : a ∈ A) : x H i a ∈ U H A Ψ := Submonoid.subset_closure ⟨i, h, h', a, ha, rfl⟩
theorem gMembership_5 (hg : g ∈ U H A Ψ) (h : ∀ i, H.wt i ≠ 0 → H.wt i ∈ Ψ → H.wt i ∈ toAffinePoint_50) : g ∈ U H A toAffinePoint_50 :=
  (show U H A Ψ ≤ U H A toAffinePoint_50 from Submonoid.closure_mono fun _ ⟨i, a, b, c⟩ => ⟨i, a, h i a b, c⟩) hg
theorem gMemMvPolynomial_3 (hg : g ∈ U H A Ψ) (h : ∀ i, H.wt i ≠ 0 → H.wt i ∈ Ψ → H.wt i ∈ Λ ∧ 0 < H.wt i ⬝ᵥ ν) : g ∈ mvPolynomialInProof_6 H Λ A ν := gMembership_5 hg h
theorem gMembership (h : g ∈ T H A) : g ∈ G H Λ A := (le_sup_left : T H A ≤ T H A ⊔ U H A Λ) h
theorem leSupRightMvPolynomialMem {a : R} (h : H.wt i ≠ 0) (h' : H.wt i ∈ Λ) (ha : a ∈ A) : x H i a ∈ G H Λ A := (le_sup_right : U H A Λ ≤ T H A ⊔ U H A Λ) (submonoidSubsetClosureMem_2 h h' ha)
theorem gMembership_2 (h : g ∈ mvPolynomialInProof_6 H Λ A ν) : g ∈ G H Λ A := (le_sup_right : U H A Λ ≤ T H A ⊔ U H A Λ) (gMembership_5 h fun _ _ a => a.1)
theorem mvPolynomialMembership_7 {a : R} (h' : H.wt i ∈ Λ) (h : 0 < H.wt i ⬝ᵥ ν) (ha : a ∈ A) : x H i a ∈ mvPolynomialInProof_6 H Λ A ν :=
  submonoidSubsetClosureMem_2 (Ψ := {v | v ∈ Λ ∧ 0 < v ⬝ᵥ ν}) (valueNeZero_39 h.ne') ⟨h', h⟩ ha
theorem submonoidClosureLe {P : FlipCondition n R → Prop} (o : P 1) (r : ∀ i, H.wt i ≠ 0 → H.wt i ∈ Ψ → ∀ a ∈ A, P (x H i a))
    (m : ∀ a b, P a → P b → P (a * b)) (h : g ∈ U H A Ψ) : P g := by
  let S : Submonoid (FlipCondition n R) := ⟨⟨{g | P g}, fun a b => m _ _ a b⟩, o⟩
  have : U H A Ψ ≤ S := Submonoid.closure_le.2 (by rintro _ ⟨i, a, b, c, d, rfl⟩; exact r i a b c d)
  exact this h
theorem submonoidOneIdentity {P : FlipCondition n R → Prop} (t : ∀ u : Fin l → Rˣ, (∀ k, u k ∈ A.toSubmonoid.units) → P (logBound_4 H u))
    (r : ∀ i, H.wt i ≠ 0 → H.wt i ∈ Λ → ∀ a ∈ A, P (x H i a)) (m : ∀ a b, P a → P b → P (a * b)) (h : g ∈ G H Λ A) : P g := by
  let S : Submonoid (FlipCondition n R) := ⟨⟨{g | P g}, fun a b => m _ _ a b⟩, by
    show P 1; rw [← oneIdentity_18 (H := H)]; exact t 1 fun _ => one_mem _⟩
  have : G H Λ A ≤ S := sup_le (fun _ h => by obtain ⟨u, a, rfl⟩ := coeffIff.1 h; exact t u a)
    (Submonoid.closure_le.2 (by rintro _ ⟨i, a, b, c, d, rfl⟩; exact r i a b c d))
  exact this h
theorem diffHj {A' : Subring R} (k : A ≤ A') (h : g ∈ G H Λ A) : g ∈ G H Λ A' :=
  submonoidOneIdentity (P := (· ∈ G H Λ A')) (fun u a => gMembership (coeffIff.2 ⟨u, fun s => ⟨k (a s).1, k (a s).2⟩, rfl⟩)) (fun _ a b _ c => leSupRightMvPolynomialMem a b (k c))
    (fun _ _ => mul_mem) h
theorem mulIdentity_418 (S : Submonoid (FlipCondition n R)) (h : ∀ i, H.wt i ≠ 0 → H.wt i ∈ Ψ → ∀ a ∈ A, ∃ y ∈ S, g * x H i a = y * g)
    (hu : g' ∈ U H A Ψ) : ∃ y ∈ S, g * g' = y * g :=
  submonoidClosureLe (P := fun u => ∃ y ∈ S, g * u = y * g) ⟨1, one_mem _, by simp⟩ h (fun a b ⟨y, y1Impl, y2⟩ ⟨z, z1Impl, z2Impl⟩ =>
    ⟨y * z, mul_mem y1Impl z1Impl, by rw [← mul_assoc, y2, mul_assoc, z2Impl, mul_assoc]⟩) hu
theorem mulIdentity_81 (h : g ∈ T H A) (hu : g' ∈ U H A Ψ) : ∃ y ∈ U H A Ψ, g * g' = y * g := by
  obtain ⟨u, a, rfl⟩ := coeffIff.1 h
  exact mulIdentity_418 _ (fun i b c d e => ⟨_, submonoidSubsetClosureMem_2 b c (mul_mem (sMembership_2 a _).1 e), logBoundIdentity_5 u i d⟩) hu
theorem mulEqOne_12 (h : g ∈ T H A) : ∃ g' ∈ T H A, g * g' = 1 := by
  obtain ⟨u, a, rfl⟩ := coeffIff.1 h
  exact ⟨_, coeffIff.2 ⟨u⁻¹, fun k => inv_mem (a k), rfl⟩, logBoundEqOne u⟩
theorem mulEqOne_27 (γ : TwoFamGenSymData H R) (h : H.wt i ≠ 0) (a : R) : x H i a * x H i (-a) = 1 := by rw [γ.addIdentity_59 h, add_neg_cancel, oneIdentity_9]
theorem mulEqOne_6 {a b a' b' : FlipCondition n R} (h : a * a' = 1) (h' : b * b' = 1) : a * b * (b' * a') = 1 := by
  rw [mul_assoc, ← mul_assoc b, h', one_mul, h]
theorem invInv (γ : TwoFamGenSymData H R) (h : g ∈ U H A Ψ) : ∃ g' ∈ U H A Ψ, g * g' = 1 :=
  submonoidClosureLe (P := fun g => ∃ g' ∈ U H A Ψ, g * g' = 1) ⟨1, one_mem _, one_mul _⟩ (fun _ a b c d => ⟨_, submonoidSubsetClosureMem_2 a b (neg_mem d), mulEqOne_27 γ a c⟩)
    (fun _ _ ⟨_, a, b⟩ ⟨_, c, d⟩ => ⟨_, mul_mem c a, mulEqOne_6 b d⟩) h
theorem mulEqOne (γ : TwoFamGenSymData H R) (h : g ∈ G H Λ A) : ∃ g' ∈ G H Λ A, g * g' = 1 :=
  submonoidOneIdentity (P := fun g => ∃ g' ∈ G H Λ A, g * g' = 1) (fun u a => ⟨_, gMembership (coeffIff.2 ⟨u⁻¹, fun k => inv_mem (a k), rfl⟩), logBoundEqOne u⟩)
    (fun _ a b c d => ⟨_, leSupRightMvPolynomialMem a b (neg_mem d), mulEqOne_27 γ a c⟩) (fun _ _ ⟨_, a, b⟩ ⟨_, c, d⟩ => ⟨_, mul_mem c a, mulEqOne_6 b d⟩) h
theorem logBoundDiagonal (γ : TwoFamGenSymData H R) (h : g ∈ G H Λ A) : MvPolynomialIsHomogeneousCondition H.L g :=
  submonoidOneIdentity (fun u _ => logBound_51 u) (fun _ a _ c _ => γ.mulInverseCancelTwo a c) (fun _ _ => MvPolynomialIsHomogeneousCondition.mul) h
theorem diagonalMemSubmodule_2 (h : 0 ∈ Ψ) (d : Fin n → R) : diagonal d ∈ submoduleInProof_7 H R Ψ := fun _ _ a => diagonal_apply_ne _ fun e => a (by simpa [e] using h)
theorem gMemSubmodule (h : g ∈ G H Λ A) : g ∈ submoduleInProof_7 H R Λ :=
  submonoidOneIdentity (P := (· ∈ submoduleInProof_7 H R Λ)) (fun _ _ => diagonalMemSubmodule_2 (zero_mem Λ) _) (fun i _ b c _ => by
    show x H i c ∈ _
    rw [x, pow_two (ad H.L R (Pi.single i 1))]
    exact add_mem (add_mem (diagonalMemSubmodule_2 (zero_mem Λ) _) (Submodule.smul_mem _ _ (singleMemSubmodule_2 b)))
      (Submodule.smul_mem _ _ (mulMemSubmodule (singleMemSubmodule_2 b) (singleMemSubmodule_2 b) fun _ a _ b => add_mem a b)))
    (fun _ _ a b => mulMemSubmodule a b fun _ a _ b => add_mem a b) h
theorem aMembership_3 (h2 : IsUnit (2 : A)) (h : g ∈ G H Λ A) (a b) : g a b ∈ A := by
  obtain ⟨g, -, rfl⟩ := (subringIdentity_2 A h2 Λ).ge h
  exact (g a b).2

theorem StdIsUnitSepKaData.tor (γ : StdIsUnitSepKaData H R) (h : MvPolynomialIsHomogeneousCondition H.L g) (e : g * g' = 1) (s : g ∈ submoduleInProof_7 H R {0}) (ha : ∀ i, g i i ∈ A) : g ∈ T H A := by
  have s1 : ∀ a b, H.wt a ≠ H.wt b → g a b = 0 := fun a b f => s a b (sub_ne_zero.2 f)
  have s2 : ∀ a b, H.wt a ≠ 0 → a ≠ b → g a b = 0 := fun a b f k => s1 a b fun z => k (H.one a b z f)
  have s3Impl : ∀ a b, H.wt b ≠ 0 → a ≠ b → g a b = 0 := fun a b f k => s1 a b fun z => k (H.one b a z.symm f).symm
  have c0 : ∀ i, H.wt i = 0 → g *ᵥ Pi.single i 1 = Pi.single i 1 := fun i hi => sub_eq_zero.1 (γ.inj (by
    have d : ad H.L R (Pi.single i 1) = diagonal fun a => (H.L.c i a a : R) := by
      rw [derivativeEqCoeff]; ext a b
      by_cases f : a = b
      · simp [f]
      · simp [f, show H.L.c i a b = 0 from by_contra fun z => f (aIdentity_34 hi z).1]
    have z : ∀ a, H.wt a = 0 → H.L.c i a a = 0 := fun a f => by_contra fun z => (aIdentity_34 hi z).2 f
    rw [subIdentity, h.singleIdentity_3 e, show g * ad H.L R (Pi.single i 1) = ad H.L R (Pi.single i 1) * g from ?_, mul_assoc, e, mul_one, sub_self]
    rw [d]; ext a b
    rw [mul_diagonal, diagonal_mul]
    by_cases f : a = b
    · rw [f, mul_comm]
    by_cases f1 : H.wt a = 0
    · by_cases f2 : H.wt b = 0
      · simp [z a f1, z b f2]
      · simp [s3Impl a b f2 f]
    · simp [s2 a b f1 f]))
  have d0 : ∀ a b, a ≠ b → g a b = 0 := fun a b f => by
    by_cases f2 : H.wt b = 0
    · simpa [f] using congrFun (c0 b f2) a
    · exact s3Impl a b f2 f
  have d1 : ∀ a, H.wt a = 0 → g a a = 1 := fun a f => by simpa using congrFun (c0 a f) a
  obtain ⟨d, rfl⟩ : ∃ d, g = diagonal d := ⟨fun a => g a a, Matrix.ext fun a b => by
    by_cases f : a = b
    · simp [f]
    · simp [f, d0 a b f]⟩
  simp only [diagonal_apply_eq] at d1 ha
  have mu : ∀ {i a b}, H.L.c i a b ≠ 0 → d a = d i * d b := fun {i a b} f => (γ.str _ _ _ f).mul_left_cancel (by
    have := h (Pi.single i 1)
    rw [diagonalEqSingle, matrixMapSmulEq, derivativeEqCoeff] at this
    have := congrFun (congrFun this a) b
    simp only [diagonal_mul, mul_diagonal, Matrix.smul_apply, map_apply, diagonal_apply_eq, smul_eq_mul] at this
    linear_combination this)
  have op : ∀ {i j}, H.wt i + H.wt j = 0 → d i * d j = 1 := fun {i j} f => by
    by_cases z : H.wt i = 0
    · rw [d1 i z, d1 j (by simpa [z] using f), one_mul]
    obtain ⟨_, _, c, -⟩ := γ.arithmeticActionIdentity_3 i j z f
    obtain ⟨a, k⟩ := mid c
    rw [← mu k, d1 a ((H.grImpl _ _ _ k).trans f)]
  choose b hb using γ.hasFDerivAtIdentity.base.1
  choose o ho using topInProof γ.hasFDerivAtIdentity
  let u : Fin l → Rˣ := fun k => ⟨d (b k), d (o (b k)), op (ho _), (mul_comm _ _).trans (op (ho _))⟩
  have valuationSubringInProof_2 : ∀ {i j}, H.wt i + H.wt j = 0 → d i = subMemSubmodule u (H.wt i) → d j = subMemSubmodule u (H.wt j) := fun {i j} f k =>
    (subMemSubmodule u (H.wt i)).isUnit.mul_left_cancel (by rw [← Units.val_mul, ← addEqMul_4, f, oneIdentity_16, ← k, op f, Units.val_one])
  have key : ∀ N : ℕ, ∀ i, 0 ≤ H.wt i → H.wt i ⬝ᵥ 1 < N → d i = subMemSubmodule u (H.wt i) := fun N => by
    induction N with
    | zero => exact fun i a c => (c.not_ge (dotProduct_nonneg_of_nonneg a zero_le_one)).elim
    | succ N ih =>
      intro i a c
      by_cases z : H.wt i = 0
      · rw [d1 i z, z, oneIdentity_16, Units.val_one]
      obtain ⟨_, ν, cr, -⟩ := γ.arithmeticActionIdentity_3 i _ z (ho i)
      obtain ⟨k, hk⟩ : ∃ k, 0 < H.wt i k * ν k := by
        by_contra! f
        have : H.wt i ⬝ᵥ ν ≤ 0 := Finset.sum_nonpos fun k _ => f k
        rw [cr.two] at this; omega
      have k1Impl : 0 < ν k := pos_of_mul_pos_right hk (a k)
      have k2Impl : 0 < H.wt i k := pos_of_mul_pos_left hk k1Impl.le
      obtain ⟨s, hs⟩ := transitionMapImpl cr (a := b k) (by rw [hb]; simpa using k1Impl)
      have e1 := H.grImpl _ _ _ hs
      have e2 : H.wt (o s) = H.wt i - Pi.single k 1 := by rw [eq_neg_of_add_eq_zero_right (ho s), ← hb, e1]; abel
      have := valuationSubringInProof_2 ((add_comm _ _).trans (ho s)) (ih (o s) (fun t => by
        have : 0 ≤ H.wt i t := a t
        rw [e2]
        show (0 : ℤ) ≤ H.wt i t - (Pi.single k 1 : Fin l → ℤ) t
        rw [Pi.single_apply]
        split_ifs with f
        · subst f; omega
        · omega) (by rw [e2, sub_dotProduct, single_dotProduct]; simp only [Pi.one_apply]; omega))
      exact (subMemSubmodule u (H.wt s)).isUnit.mul_right_cancel (by rw [← Units.val_mul, ← addEqMul_4, ← e1, hb, singleIdentity_13, ← this, ← mu hs])
  have k2Impl : ∀ i, 0 ≤ H.wt i → d i = subMemSubmodule u (H.wt i) := fun i a => key ((H.wt i ⬝ᵥ 1).toNat + 1) i a (by omega)
  refine coeffIff.2 ⟨u, fun k => ⟨ha _, ha _⟩, congrArg _ (funext fun i => (γ.hasFDerivAtIdentity.base.2 i).elim (k2Impl i) fun a => ?_)⟩
  exact valuationSubringInProof_2 ((add_comm _ _).trans (ho i)) (k2Impl _ (by rw [eq_neg_of_add_eq_zero_right (ho i)]; exact neg_nonneg.2 a))

end PureShimura.ChevalleyGroups.Decompositions
