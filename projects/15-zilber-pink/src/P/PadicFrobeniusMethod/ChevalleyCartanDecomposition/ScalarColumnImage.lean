import Mathlib
import P.PureShimuraVarieties.LieLattices.Std
import P.PureShimuraVarieties.HermitianSymmetricDomains.EvalDistinctExpSymCondition
set_option autoImplicit false
noncomputable section

namespace PureShimura.ChevalleyGroups.SumReverseKaTheory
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

end PureShimura.ChevalleyGroups.SumReverseKaTheory

namespace PureShimura.ChevalleyGroups
open Matrix
open SubgroupZModCondition (SingleSubmoduleSpanCoprimeData)

variable {n l : ℕ} {O : Type} [CommRing O]

def IdealCondition_9 (J : Ideal O) (M : FlipCondition n O) : Prop := ∀ i j, M i j ∈ J
def SubalgebraCondition_18 (J : Ideal O) (v : MatrixMvPolynomialCondition n O) : Prop := ∀ i, v i ∈ J

section finiteIndexInProof_44
variable {J J' : Ideal O} {M N : FlipCondition n O}
theorem idealCondition_33 (h : IdealCondition_9 J M) (h' : IdealCondition_9 J N) : IdealCondition_9 J (M + N) := fun i j => by
  rw [Matrix.add_apply]; exact J.add_mem (h i j) (h' i j)
theorem idealCondition_43 (h : IdealCondition_9 J M) (h' : IdealCondition_9 J N) : IdealCondition_9 J (M - N) := fun i j => by
  rw [Matrix.sub_apply]; exact J.sub_mem (h i j) (h' i j)
theorem idealCondition_26 : IdealCondition_9 J (0 : FlipCondition n O) := fun i j => by rw [Matrix.zero_apply]; exact J.zero_mem
theorem idealCondition_47 (hJImpl : J ≤ J') (h : IdealCondition_9 J M) : IdealCondition_9 J' M := fun i j => hJImpl (h i j)
theorem idealCondition_44 (h : IdealCondition_9 J M) (h' : IdealCondition_9 J' N) : IdealCondition_9 (J * J') (M * N) := fun i j => by
  rw [Matrix.mul_apply]; exact Ideal.sum_mem _ fun k _ => Ideal.mul_mem_mul (h i k) (h' k j)
theorem idealCondition_32 (h' : IdealCondition_9 J N) : IdealCondition_9 J (M * N) := fun i j => by
  rw [Matrix.mul_apply]; exact Ideal.sum_mem _ fun k _ => J.mul_mem_left _ (h' k j)
theorem idealCondition_29 (h : IdealCondition_9 J M) : IdealCondition_9 J (M * N) := fun i j => by
  rw [Matrix.mul_apply]; exact Ideal.sum_mem _ fun k _ => J.mul_mem_right _ (h i k)
theorem idealCondition_30 {a : O} (ha : a ∈ J) (M : FlipCondition n O) : IdealCondition_9 J (a • M) := fun i j => by
  rw [Matrix.smul_apply, smul_eq_mul]; exact J.mul_mem_right _ ha
theorem idealConditionSum {L : List (FlipCondition n O)} (h : ∀ M ∈ L, IdealCondition_9 J M) : IdealCondition_9 J L.sum := by
  induction L with
  | nil => exact idealCondition_26
  | cons M L ih =>
    rw [List.sum_cons]
    exact idealCondition_33 (h M List.mem_cons_self) (ih fun N hN => h N (List.mem_cons_of_mem _ hN))
theorem mulVecDotProduct_7 (h : IdealCondition_9 J M) (v : MatrixMvPolynomialCondition n O) : SubalgebraCondition_18 J (M *ᵥ v) := fun i => by
  simp only [mulVec, dotProduct]; exact Ideal.sum_mem _ fun k _ => J.mul_mem_right _ (h i k)
theorem mulVecDotProduct_6 {v : MatrixMvPolynomialCondition n O} (h : IdealCondition_9 J M) (h' : SubalgebraCondition_18 J' v) : SubalgebraCondition_18 (J * J') (M *ᵥ v) := fun i => by
  simp only [mulVec, dotProduct]; exact Ideal.sum_mem _ fun k _ => Ideal.mul_mem_mul (h i k) (h' k)
end finiteIndexInProof_44

section X
variable (H : SingleSubmoduleSpanCoprimeData n l)

def singleProd (h2 : O) (i : Fin n) (a : O) : FlipCondition n O :=
  1 + a • ad H.L O (Pi.single i 1) + (h2 * a ^ 2) • ad H.L O (Pi.single i 1) ^ 2
def singleProdProd (h2 : O) (L : List (Fin n)) (a : Fin n → O) : FlipCondition n O := (L.map fun i => singleProd H h2 i (a i)).prod

variable {H} {I : Ideal O} {h2 : O}

theorem idealConditionSingleProd {a : O} (ha : a ∈ I) (i : Fin n) : IdealCondition_9 I (singleProd H h2 i a - 1) := by
  rw [singleProd, add_assoc, add_sub_cancel_left]
  exact idealCondition_33 (idealCondition_30 ha _) (idealCondition_30 (I.mul_mem_left _ (I.pow_mem_of_mem ha 2 two_pos)) _)

theorem idealCondition_45 (L : List (Fin n)) {a : Fin n → O} (ha : ∀ i, a i ∈ I) : IdealCondition_9 I (singleProdProd H h2 L a - 1) := by
  induction L with
  | nil => simp only [singleProdProd, List.map_nil, List.prod_nil, sub_self]; exact idealCondition_26
  | cons i L ih =>
    simp only [singleProdProd, List.map_cons, List.prod_cons] at ih ⊢
    rw [show singleProd H h2 i (a i) * (L.map fun i => singleProd H h2 i (a i)).prod - 1 =
      (singleProd H h2 i (a i) - 1) * (L.map fun i => singleProd H h2 i (a i)).prod + ((L.map fun i => singleProd H h2 i (a i)).prod - 1) by noncomm_ring]
    exact idealCondition_33 (idealCondition_29 (idealConditionSingleProd (ha i) i)) ih

theorem idealConditionSingleProd_2 {a b : O} {m : ℕ} (ha : a ∈ I) (hb : b ∈ I) (hab : a - b ∈ I ^ m) (i : Fin n) :
    IdealCondition_9 (I ^ (m + 1)) (singleProd H h2 i a - singleProd H h2 i b - (a - b) • ad H.L O (Pi.single i 1)) := by
  have e : singleProd H h2 i a - singleProd H h2 i b - (a - b) • ad H.L O (Pi.single i 1) =
      (h2 * (a + b) * (a - b)) • ad H.L O (Pi.single i 1) ^ 2 := by
    simp only [singleProd]; module
  rw [e]
  refine idealCondition_30 ?_ _
  rw [pow_succ, mul_comm (h2 * (a + b)) (a - b)]
  exact Ideal.mul_mem_mul hab (I.mul_mem_left _ (I.add_mem ha hb))

theorem idealConditionGtSingle (L : List (Fin n)) {a b : Fin n → O} {m : ℕ} (ha : ∀ i, a i ∈ I) (hb : ∀ i, b i ∈ I)
    (hab : ∀ i, a i - b i ∈ I ^ m) : IdealCondition_9 (I ^ (m + 1)) (singleProdProd H h2 L a - singleProdProd H h2 L b -
      (L.map fun i => (a i - b i) • ad H.L O (Pi.single i 1)).sum) := by
  induction L with
  | nil => simp only [singleProdProd, List.map_nil, List.prod_nil, List.sum_nil, sub_self]; exact idealCondition_26
  | cons i L ih =>
    simp only [singleProdProd, List.map_cons, List.prod_cons, List.sum_cons] at ih ⊢
    set P := (L.map fun i => singleProd H h2 i (a i)).prod
    set Q := (L.map fun i => singleProd H h2 i (b i)).prod
    set S := (L.map fun i => (a i - b i) • ad H.L O (Pi.single i 1)).sum
    set X := singleProd H h2 i (a i)
    set Y := singleProd H h2 i (b i)
    set D := (a i - b i) • ad H.L O (Pi.single i 1)
    have hS : IdealCondition_9 (I ^ m) S := idealConditionSum fun M hM => by
      obtain ⟨j, -, rfl⟩ := List.mem_map.1 hM
      exact idealCondition_30 (hab j) _
    have hPQ : IdealCondition_9 (I ^ m) (P - Q) := by
      rw [show P - Q = (P - Q - S) + S by abel]
      exact idealCondition_33 (idealCondition_47 (Ideal.pow_le_pow_right m.le_succ) ih) hS
    rw [show X * P - Y * Q - (D + S) = (X - Y - D) * P + D * (P - 1) + (Y - 1) * (P - Q) + (P - Q - S) by noncomm_ring]
    refine idealCondition_33 (idealCondition_33 (idealCondition_33 (idealCondition_29 (idealConditionSingleProd_2 (ha i) (hb i) (hab i) i)) ?_) ?_) ih
    · rw [smul_mul_assoc, pow_succ]
      intro r s
      rw [Matrix.smul_apply, smul_eq_mul]
      exact Ideal.mul_mem_mul (hab i) (idealCondition_32 (idealCondition_45 L ha) r s)
    · rw [pow_succ']
      exact idealCondition_44 (idealConditionSingleProd (hb i) i) hPQ
end X

section AddSubgroupIsOpenDifferentiableOn
variable {H : SingleSubmoduleSpanCoprimeData n l}

theorem valueEqZero_1421 {k m i : Fin n} (hk : H.wt k = 0) (hm : m ≠ i) : H.L.c k m i = 0 := by
  obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.1 (H.isCartanSubalgebraInProof k i hk)
  have := congrFun hr m
  simp [ad, Pi.single_apply, hm, mulVec, dotProduct] at this
  simpa [eq_comm] using this

theorem mulVecDotProductEq_31 (x y : MatrixMvPolynomialCondition n O) : ad H.L O x *ᵥ y = -(ad H.L O y *ᵥ x) := by
  ext m
  simp only [ad, mulVec, dotProduct, Matrix.sum_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, Pi.neg_apply,
    Finset.sum_mul, ← Finset.sum_neg_distrib]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  rw [H.L.alt j k m]; push_cast; ring

theorem sumIdentity_712 (y : MatrixMvPolynomialCondition n O) (m i : Fin n) : ad H.L O y m i = ∑ k, y k * (H.L.c k m i : O) := by
  simp [ad, Matrix.sum_apply]

theorem singleIdentity_133 {y₀ : MatrixMvPolynomialCondition n O} (hy : AddSubgroupIsOpenDifferentiableOn H y₀) (i : Fin n) :
    ad H.L O y₀ *ᵥ Pi.single i 1 = ad H.L O y₀ i i • Pi.single i 1 := by
  ext m
  rw [mulVec_single_one]
  by_cases hm : m = i
  · subst hm; simp
  · simp only [Pi.smul_apply, Pi.single_apply, hm, if_false, smul_eq_mul, mul_zero, transpose_apply]
    show ad H.L O y₀ m i = 0
    rw [sumIdentity_712]
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases hk : H.wt k = 0
    · rw [valueEqZero_1421 hk hm]; simp
    · rw [hy k hk, zero_mul]

theorem singleIdentity_139 {y₀ : MatrixMvPolynomialCondition n O} (hy : AddSubgroupIsOpenDifferentiableOn H y₀) (i : Fin n) :
    ad H.L O (Pi.single i 1) *ᵥ y₀ = -(ad H.L O y₀ i i • Pi.single i 1) := by
  rw [mulVecDotProductEq_31, singleIdentity_133 hy]
end AddSubgroupIsOpenDifferentiableOn

section AlgImpl
variable (H : SingleSubmoduleSpanCoprimeData n l)
def univFilter_58 : List (Fin n) := (Finset.univ.filter fun i => H.wt i ≠ 0).toList
def univFilterInverse (h2 : O) (y : MatrixMvPolynomialCondition n O) (a : Fin n → O) : MatrixMvPolynomialCondition n O := singleProdProd H h2 (univFilter_58 H) a *ᵥ y
def inverseInProof_2 (h2 : O) (y₀ y : MatrixMvPolynomialCondition n O) (a : Fin n → O) : Fin n → O := fun i =>
  if H.wt i ≠ 0 then a i + Ring.inverse (ad H.L O y₀ i i) * univFilterInverse H h2 y a i else 0
variable {H}

theorem sumIdentity_478 (L : List (Fin n)) (f : Fin n → FlipCondition n O) (v : MatrixMvPolynomialCondition n O) :
    (L.map f).sum *ᵥ v = (L.map fun j => f j *ᵥ v).sum := by
  induction L with
  | nil => simp
  | cons j L ih => simp [add_mulVec, ih]

theorem mulVecDotProductEq_33 (d : O) (M : FlipCondition n O) (v : MatrixMvPolynomialCondition n O) : (d • M) *ᵥ v = d • (M *ᵥ v) := by
  ext m; simp [mulVec, dotProduct, Finset.mul_sum, mul_assoc]

theorem univFilterEqMul {y₀ : MatrixMvPolynomialCondition n O} (hy : AddSubgroupIsOpenDifferentiableOn H y₀) (d : Fin n → O) :
    ((univFilter_58 H).map fun j => d j • ad H.L O (Pi.single j 1)).sum *ᵥ y₀ = fun i =>
      if H.wt i ≠ 0 then -(d i * ad H.L O y₀ i i) else 0 := by
  rw [sumIdentity_478]
  simp only [mulVecDotProductEq_33, singleIdentity_139 hy, univFilter_58, Finset.sum_toList]
  ext m
  simp [Finset.sum_apply, Pi.single_apply]
  split_ifs <;> simp

theorem existsSubring_14 (I : Ideal O) [IsAdicComplete I O] {h2 : O} (h2s : 2 * h2 = 1) (y₀ y : MatrixMvPolynomialCondition n O) (hy0 : AddSubgroupIsOpenDifferentiableOn H y₀)
    (hu : ∀ i, H.wt i ≠ 0 → IsUnit (ad H.L O y₀ i i)) (hy : ∀ i, (y - y₀) i ∈ I) :
    ∃ k ∈ H.K (⊤ : Subring O), ForAllDataStdCondition I k 1 ∧ AddSubgroupIsOpenDifferentiableOn H (k *ᵥ y) := by
  classical
  have hIMembership : ∀ a : Fin n → O, (∀ i, a i ∈ I) → ∀ i, inverseInProof_2 H h2 y₀ y a i ∈ I := by
    intro a ha i
    simp only [inverseInProof_2]
    split_ifs with hi
    · refine I.add_mem (ha i) (I.mul_mem_left _ ?_)
      have e : univFilterInverse H h2 y a = (singleProdProd H h2 (univFilter_58 H) a - 1) *ᵥ y + (y - y₀) + y₀ := by
        simp only [univFilterInverse, sub_mulVec, one_mulVec]; abel
      rw [e, Pi.add_apply, Pi.add_apply, hy0 i hi, add_zero]
      exact I.add_mem (mulVecDotProduct_7 (idealCondition_45 _ ha) y i) (hy i)
    · exact I.zero_mem
  have hCoeffMemSubring : ∀ (m : ℕ) (a b : Fin n → O), (∀ i, a i ∈ I) → (∀ i, b i ∈ I) → (∀ i, a i - b i ∈ I ^ m) →
      ∀ i, inverseInProof_2 H h2 y₀ y a i - inverseInProof_2 H h2 y₀ y b i ∈ I ^ (m + 1) := by
    intro m a b ha hb hab i
    simp only [inverseInProof_2]
    split_ifs with hi
    · set S := ((univFilter_58 H).map fun j => (a j - b j) • ad H.L O (Pi.single j 1)).sum with hSdef
      have hS : IdealCondition_9 (I ^ m) S := idealConditionSum fun M hM => by
        obtain ⟨j, -, rfl⟩ := List.mem_map.1 hM
        exact idealCondition_30 (hab j) _
      have e : univFilterInverse H h2 y a - univFilterInverse H h2 y b = (singleProdProd H h2 (univFilter_58 H) a - singleProdProd H h2 (univFilter_58 H) b - S) *ᵥ y +
          S *ᵥ (y - y₀) + S *ᵥ y₀ := by
        simp only [univFilterInverse, sub_mulVec, mulVec_sub]; abel
      have e' := congrFun e i
      simp only [Pi.sub_apply, Pi.add_apply] at e'
      have hR : ((singleProdProd H h2 (univFilter_58 H) a - singleProdProd H h2 (univFilter_58 H) b - S) *ᵥ y) i + (S *ᵥ (y - y₀)) i ∈ I ^ (m + 1) :=
        Ideal.add_mem _ (mulVecDotProduct_7 (idealConditionGtSingle _ ha hb hab) y i) (by rw [pow_succ]; exact mulVecDotProduct_6 hS hy i)
      have hMulIdentity_284 : (S *ᵥ y₀) i = -((a i - b i) * ad H.L O y₀ i i) := by
        rw [hSdef, univFilterEqMul hy0]; simp [hi]
      have hinv : Ring.inverse (ad H.L O y₀ i i) * ad H.L O y₀ i i = 1 := Ring.inverse_mul_cancel _ (hu i hi)
      have : a i + Ring.inverse (ad H.L O y₀ i i) * univFilterInverse H h2 y a i - (b i + Ring.inverse (ad H.L O y₀ i i) * univFilterInverse H h2 y b i) =
          Ring.inverse (ad H.L O y₀ i i) * (((singleProdProd H h2 (univFilter_58 H) a - singleProdProd H h2 (univFilter_58 H) b - S) *ᵥ y) i + (S *ᵥ (y - y₀)) i) +
          (a i - b i) * (1 - Ring.inverse (ad H.L O y₀ i i) * ad H.L O y₀ i i) := by
        have e2 : univFilterInverse H h2 y a i = univFilterInverse H h2 y b i + (((singleProdProd H h2 (univFilter_58 H) a - singleProdProd H h2 (univFilter_58 H) b - S) *ᵥ y) i +
          (S *ᵥ (y - y₀)) i) + -((a i - b i) * ad H.L O y₀ i i) := by rw [← hMulIdentity_284]; linear_combination e'
        rw [e2]; ring
      rw [this, hinv, sub_self, mul_zero, add_zero]
      exact Ideal.mul_mem_left _ _ hR
    · simp
  let sq : ℕ → Fin n → O := fun k => (inverseInProof_2 H h2 y₀ y)^[k] 0
  have hAddEqIterateSuccApply : ∀ k, sq (k + 1) = inverseInProof_2 H h2 y₀ y (sq k) := fun k => Function.iterate_succ_apply' _ _ _
  have hsIImpl : ∀ k i, sq k i ∈ I := by
    intro k
    induction k with
    | zero => intro i; exact I.zero_mem
    | succ k ih => intro i; rw [hAddEqIterateSuccApply]; exact hIMembership _ ih i
  have hd : ∀ k i, sq (k + 1) i - sq k i ∈ I ^ (k + 1) := by
    intro k
    induction k with
    | zero => intro i; rw [hAddEqIterateSuccApply, zero_add, pow_one]; exact I.sub_mem (hIMembership _ (hsIImpl 0) i) (hsIImpl 0 i)
    | succ k ih =>
      intro i
      have := hCoeffMemSubring (k + 1) (sq (k + 1)) (sq k) (hsIImpl _) (hsIImpl _) ih i
      rwa [← hAddEqIterateSuccApply (k + 1), ← hAddEqIterateSuccApply k] at this
  have hc : ∀ m k, m ≤ k → ∀ i, sq k i - sq m i ∈ I ^ m := by
    intro m k hk
    induction k, hk using Nat.le_induction with
    | base => intro i; rw [sub_self]; exact zero_mem _
    | succ k hk ih =>
      intro i
      rw [show sq (k + 1) i - sq m i = (sq (k + 1) i - sq k i) + (sq k i - sq m i) by ring]
      exact add_mem (Ideal.pow_le_pow_right (by omega) (hd k i)) (ih i)
  have hmodImpl : ∀ (J : Ideal O) (x z : O), x ≡ z [SMOD (J • ⊤ : Submodule O O)] ↔ x - z ∈ J := by
    intro J x z
    rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top]
  have hlim : ∀ i, ∃ L : O, ∀ k, sq k i - L ∈ I ^ k := by
    intro i
    obtain ⟨L, hL⟩ := IsPrecomplete.prec' (I := I) (fun k => sq k i) (fun {m k} hmkImpl => by
      rw [hmodImpl]; rw [← neg_sub]; exact neg_mem (hc m k hmkImpl i))
    exact ⟨L, fun k => (hmodImpl _ _ _).1 (hL k)⟩
  choose L hL using hlim
  have coeFinsetProd_2 : ∀ i, L i ∈ I := fun i => by
    have := hL i 1
    rw [pow_one] at this
    rw [show L i = sq 1 i - (sq 1 i - L i) by ring]
    exact I.sub_mem (hsIImpl 1 i) this
  have hfix : ∀ i, inverseInProof_2 H h2 y₀ y L i = L i := by
    intro i
    rw [← sub_eq_zero]
    refine IsHausdorff.haus' (I := I) _ fun k => (hmodImpl _ _ _).2 ?_
    rw [sub_zero, show inverseInProof_2 H h2 y₀ y L i - L i = (inverseInProof_2 H h2 y₀ y L i - inverseInProof_2 H h2 y₀ y (sq k) i) + (sq (k + 1) i - L i) by
      rw [hAddEqIterateSuccApply]; ring]
    refine add_mem (Ideal.pow_le_pow_right k.le_succ (hCoeffMemSubring k L (sq k) coeFinsetProd_2 (hsIImpl k) (fun j => ?_) i))
      (Ideal.pow_le_pow_right k.le_succ (hL i (k + 1)))
    rw [← neg_sub]; exact neg_mem (hL j k)
  refine ⟨singleProdProd H h2 (univFilter_58 H) L, ?_, fun i j => idealCondition_45 _ coeFinsetProd_2 i j, fun i hi => ?_⟩
  · refine Submonoid.list_prod_mem _ fun g hg => ?_
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hg
    have hj' : H.wt j ≠ 0 := by simpa [univFilter_58] using hj
    exact Submonoid.subset_closure (Or.inr ⟨j, hj', L j, trivial, h2, h2s, rfl⟩)
  · have h := hfix i
    simp only [inverseInProof_2, hi, ne_eq, not_false_eq_true, if_true, add_eq_left] at h
    have h' := congrArg (ad H.L O y₀ i i * ·) h
    simp only [mul_zero, ← mul_assoc, Ring.mul_inverse_cancel _ (hu i hi), one_mul] at h'
    exact h'
end AlgImpl

section kaInProof_3
open PureShimura.L PureShimura.ChevalleyGroups.SumReverseKaTheory
variable {H : SingleSubmoduleSpanCoprimeData n l}

theorem lIdentity_22 (I : Ideal O) [IsAdicComplete I O] (Φ : (Fin n → O) → Fin n → O)
    (hIMembership : ∀ a, (∀ i, a i ∈ I) → ∀ i, Φ a i ∈ I)
    (hCoeffMemSubring : ∀ (m : ℕ) (a b : Fin n → O), (∀ i, a i ∈ I) → (∀ i, b i ∈ I) → (∀ i, a i - b i ∈ I ^ m) →
      ∀ i, Φ a i - Φ b i ∈ I ^ (m + 1)) :
    ∃ L : Fin n → O, (∀ i, L i ∈ I) ∧ Φ L = L := by
  let sq : ℕ → Fin n → O := fun k => Φ^[k] 0
  have hAddEqIterateSuccApply : ∀ k, sq (k + 1) = Φ (sq k) := fun k => Function.iterate_succ_apply' _ _ _
  have hsIImpl : ∀ k i, sq k i ∈ I := by
    intro k
    induction k with
    | zero => intro i; exact I.zero_mem
    | succ k ih => intro i; rw [hAddEqIterateSuccApply]; exact hIMembership _ ih i
  have hd : ∀ k i, sq (k + 1) i - sq k i ∈ I ^ (k + 1) := by
    intro k
    induction k with
    | zero => intro i; rw [hAddEqIterateSuccApply, zero_add, pow_one]; exact I.sub_mem (hIMembership _ (hsIImpl 0) i) (hsIImpl 0 i)
    | succ k ih =>
      intro i
      have := hCoeffMemSubring (k + 1) (sq (k + 1)) (sq k) (hsIImpl _) (hsIImpl _) ih i
      rwa [← hAddEqIterateSuccApply (k + 1), ← hAddEqIterateSuccApply k] at this
  have hc : ∀ m k, m ≤ k → ∀ i, sq k i - sq m i ∈ I ^ m := by
    intro m k hk
    induction k, hk using Nat.le_induction with
    | base => intro i; rw [sub_self]; exact zero_mem _
    | succ k hk ih =>
      intro i
      rw [show sq (k + 1) i - sq m i = (sq (k + 1) i - sq k i) + (sq k i - sq m i) by ring]
      exact add_mem (Ideal.pow_le_pow_right (by omega) (hd k i)) (ih i)
  have hmodImpl : ∀ (J : Ideal O) (x z : O), x ≡ z [SMOD (J • ⊤ : Submodule O O)] ↔ x - z ∈ J := by
    intro J x z
    rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top]
  have hlim : ∀ i, ∃ L : O, ∀ k, sq k i - L ∈ I ^ k := by
    intro i
    obtain ⟨L, hL⟩ := IsPrecomplete.prec' (I := I) (fun k => sq k i) (fun {m k} hmkImpl => by
      rw [hmodImpl]; rw [← neg_sub]; exact neg_mem (hc m k hmkImpl i))
    exact ⟨L, fun k => (hmodImpl _ _ _).1 (hL k)⟩
  choose L hL using hlim
  have coeFinsetProd_2 : ∀ i, L i ∈ I := fun i => by
    have := hL i 1
    rw [pow_one] at this
    rw [show L i = sq 1 i - (sq 1 i - L i) by ring]
    exact I.sub_mem (hsIImpl 1 i) this
  refine ⟨L, coeFinsetProd_2, funext fun i => ?_⟩
  rw [← sub_eq_zero]
  refine IsHausdorff.haus' (I := I) _ fun k => (hmodImpl _ _ _).2 ?_
  rw [sub_zero, show Φ L i - L i = (Φ L i - Φ (sq k) i) + (sq (k + 1) i - L i) by rw [hAddEqIterateSuccApply]; ring]
  refine add_mem (Ideal.pow_le_pow_right k.le_succ (hCoeffMemSubring k L (sq k) coeFinsetProd_2 (hsIImpl k) (fun j => ?_) i))
    (Ideal.pow_le_pow_right k.le_succ (hL i (k + 1)))
  rw [← neg_sub]; exact neg_mem (hL j k)

theorem inverseEqOne (γ : TwoFamGenSymData H O) (L : List (Fin n)) (hL : ∀ i ∈ L, H.wt i ≠ 0) (a : Fin n → O) :
    singleProdProd H (Ring.inverse 2) L a * singleProdProd H (Ring.inverse 2) L.reverse (-a) = 1 := by
  induction L with
  | nil => simp [singleProdProd]
  | cons i L ih =>
    have hx : singleProd H (Ring.inverse 2) i (a i) * singleProd H (Ring.inverse 2) i ((-a) i) = 1 :=
      mulEqOne_27 γ (hL i List.mem_cons_self) (a i)
    have ih' := ih fun j hj => hL j (List.mem_cons_of_mem _ hj)
    simp only [singleProdProd, List.reverse_cons, List.map_append, List.prod_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil, mul_one] at ih' ⊢
    rw [mul_assoc, ← mul_assoc (List.prod _), ih', one_mul, hx]

theorem inverseMemSubring {Λ : LtImpl l} (L : List (Fin n)) (hL : ∀ i ∈ L, H.wt i ≠ 0 ∧ H.wt i ∈ Λ) (a : Fin n → O) :
    singleProdProd H (Ring.inverse 2) L a ∈ G H Λ (⊤ : Subring O) := by
  refine Submonoid.list_prod_mem _ fun g hg => ?_
  obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hg
  exact leSupRightMvPolynomialMem (hL j hj).1 (hL j hj).2 (Subring.mem_top _)

theorem valueEqZero_1311 {j k : Fin n} (h : H.wt j + H.wt k ≠ 0) : PureShimura.isKillingDistinct H.L O j k = 0 := by
  have : (H.L.c j * H.L.c k).trace = 0 := by
    refine Finset.sum_eq_zero fun a _ => ?_
    rw [Matrix.diag_apply, Matrix.mul_apply]
    refine Finset.sum_eq_zero fun b _ => ?_
    by_contra hNeInProof
    have h1 := H.grImpl j b a (left_ne_zero_of_mul hNeInProof)
    have h2 := H.grImpl k a b (right_ne_zero_of_mul hNeInProof)
    exact h (funext fun t => by
      have e1 := congrFun h1 t
      have e2 := congrFun h2 t
      simp only [Pi.add_apply, Pi.zero_apply] at e1 e2 ⊢
      omega)
  simp [PureShimura.isKillingDistinct, this]

theorem singleIdentity_148 (j k : Fin n) : (ad H.L O (Pi.single j 1) * ad H.L O (Pi.single k 1)).trace = PureShimura.isKillingDistinct H.L O j k := by
  rw [← traceIdentity, single_one_dotProduct, mulVec_single_one]; rfl

theorem diagonalEqZero_4 {k : Fin n} (hk : H.wt k ≠ 0) (v : Fin n → O) : (diagonal v * ad H.L O (Pi.single k 1)).trace = 0 := by
  refine Finset.sum_eq_zero fun a _ => ?_
  rw [Matrix.diag_apply, diagonal_mul, derivativeEqCoeff, Matrix.map_apply]
  by_cases h : H.L.c k a a = 0
  · rw [h, Int.cast_zero, mul_zero]
  · exact absurd (by have := congrFun (H.grImpl k a a h); funext t; have := congrFun (H.grImpl k a a h) t; simp only [Pi.add_apply] at this; simp only [Pi.zero_apply]; omega) hk

theorem mulVecDotProduct_5 {J : Ideal O} {v : MatrixMvPolynomialCondition n O} (h : SubalgebraCondition_18 J v) (A : FlipCondition n O) : SubalgebraCondition_18 J (A *ᵥ v) := fun i => by
  simp only [mulVec, dotProduct]; exact Ideal.sum_mem _ fun k _ => J.mul_mem_left _ (h k)

theorem idealCondition_25 {J : Ideal O} {v : MatrixMvPolynomialCondition n O} (h : SubalgebraCondition_18 J v) : IdealCondition_9 J (ad H.L O v) := fun i j => by
  rw [sumIdentity_712]; exact Ideal.sum_mem _ fun k _ => J.mul_mem_right _ (h k)

theorem traceMemJ {J : Ideal O} {M : FlipCondition n O} (h : IdealCondition_9 J M) : M.trace ∈ J :=
  Ideal.sum_mem _ fun a _ => h a a

theorem existsIdealCondition (γ : TwoFamGenSymData H O) {J J' : Ideal O} {Y : FlipCondition n O} (hY : IdealCondition_9 J Y)
    (hd : ∀ j, IdealCondition_9 J' (ad H.L O (Y *ᵥ Pi.single j 1) - (Y * ad H.L O (Pi.single j 1) - ad H.L O (Pi.single j 1) * Y))) :
    ∃ w : MatrixMvPolynomialCondition n O, SubalgebraCondition_18 J w ∧ IdealCondition_9 J' (Y - ad H.L O w) := by
  have hdetImpl : IsUnit (PureShimura.isKillingDistinct H.L O).det := γ.isKillingDistinct
  set v : MatrixMvPolynomialCondition n O := fun j => (ad H.L O (Pi.single j 1) * Y).trace
  set y := (PureShimura.isKillingDistinct H.L O)⁻¹ *ᵥ v
  have hy : PureShimura.isKillingDistinct H.L O *ᵥ y = v := by rw [mulVec_mulVec, mul_nonsing_inv _ hdetImpl, one_mulVec]
  have hSubmoduleIdentity_5 : SubalgebraCondition_18 J v := fun j => traceMemJ (idealCondition_32 hY)
  refine ⟨y, mulVecDotProduct_5 hSubmoduleIdentity_5 _, ?_⟩
  have h1 : ∀ w, (ad H.L O w * (Y - ad H.L O y)).trace = 0 := fun w => by
    rw [mul_sub, trace_sub, ← traceIdentity, hy, singleIdentity_3, Finset.sum_mul, trace_sum, sub_eq_zero]
    exact Finset.sum_congr rfl fun j _ => by rw [smul_mul_assoc, trace_smul, smul_eq_mul]
  set D := Y - ad H.L O y
  intro a i
  have hcol : SubalgebraCondition_18 J' (PureShimura.isKillingDistinct H.L O *ᵥ (D *ᵥ Pi.single i 1)) := fun j => by
    have key : (ad H.L O (Pi.single j 1) * (D * ad H.L O (Pi.single i 1) - ad H.L O (Pi.single i 1) * D)).trace = 0 := by
      have := h1 (ad H.L O (Pi.single i 1) *ᵥ Pi.single j 1)
      rw [mulIdentity_3] at this
      have e1 : (ad H.L O (Pi.single j 1) * (D * ad H.L O (Pi.single i 1))).trace =
          (ad H.L O (Pi.single i 1) * ad H.L O (Pi.single j 1) * D).trace := by
        rw [← mul_assoc, trace_mul_comm, ← mul_assoc]
      rw [mul_sub, trace_sub, e1, ← mul_assoc, ← trace_sub, ← sub_mul]
      exact this
    have e2 : ad H.L O (D *ᵥ Pi.single i 1) = (ad H.L O (Y *ᵥ Pi.single i 1) - (Y * ad H.L O (Pi.single i 1) -
        ad H.L O (Pi.single i 1) * Y)) + (D * ad H.L O (Pi.single i 1) - ad H.L O (Pi.single i 1) * D) := by
      simp only [D, sub_mulVec, subIdentity, mulIdentity_3]; noncomm_ring
    rw [← single_one_dotProduct j (_ *ᵥ _), traceIdentity, e2, mul_add, trace_add, key, add_zero]
    exact traceMemJ (idealCondition_32 (hd i))
  have : D *ᵥ Pi.single i 1 = (PureShimura.isKillingDistinct H.L O)⁻¹ *ᵥ (PureShimura.isKillingDistinct H.L O *ᵥ (D *ᵥ Pi.single i 1)) := by
    rw [mulVec_mulVec, nonsing_inv_mul _ hdetImpl, one_mulVec]
  have h2 := mulVecDotProduct_5 hcol (PureShimura.isKillingDistinct H.L O)⁻¹ a
  rw [← this, mulVec_single_one] at h2
  exact h2
end kaInProof_3

section kaInProof_2
open PureShimura.L PureShimura.ChevalleyGroups.SumReverseKaTheory
variable (H : SingleSubmoduleSpanCoprimeData n l) (Λ : LtImpl l)

open Classical in
def univFilter_71 : List (Fin n) := (Finset.univ.filter fun i => H.wt i ≠ 0 ∧ H.wt i ∈ Λ).toList

theorem univFilterIff_2 (i : Fin n) : i ∈ univFilter_71 H Λ ↔ H.wt i ≠ 0 ∧ H.wt i ∈ Λ := by
  classical
  simp [univFilter_71]

variable (u₀ : Fin l → Oˣ) (g : FlipCondition n O) (op : Fin n → Fin n)
def inverseUnivFilter (a : Fin n → O) : FlipCondition n O :=
  singleProdProd H (Ring.inverse 2) (univFilter_71 H Λ) a * g * singleProdProd H (Ring.inverse 2) (univFilter_71 H Λ).reverse (-a)
def inverseLogBound (M : FlipCondition n O) (i : Fin n) : O :=
  Ring.inverse (PureShimura.isKillingDistinct H.L O i (op i)) * ((logBound_4 H u₀⁻¹ * M - 1) * ad H.L O (Pi.single (op i) 1)).trace
open Classical in
def inverseInProof_3 (a : Fin n → O) : Fin n → O := fun i =>
  if H.wt i ≠ 0 ∧ H.wt i ∈ Λ then
    a i - Ring.inverse (((subMemSubmodule u₀⁻¹ (H.wt i) : Oˣ) : O) - 1) * inverseLogBound H u₀ op (inverseUnivFilter H Λ g a) i else 0

variable {H Λ u₀ g op} {I : Ideal O}

theorem singleIdentity_134 (L : List (Fin n)) (a b : Fin n → O) :
    (L.map fun j => ((-a) j - (-b) j) • ad H.L O (Pi.single j 1)).sum = -(L.map fun j => (a j - b j) • ad H.L O (Pi.single j 1)).sum := by
  induction L with
  | nil => simp
  | cons j L ih =>
    simp only [List.map_cons, List.sum_cons, ih, Pi.neg_apply, neg_add]
    congr 1
    rw [← neg_smul]; congr 1; ring

theorem logBoundEqOne_2 (u : Fin l → Oˣ) : logBound_4 H u⁻¹ * logBound_4 H u = 1 := by
  rw [logBoundIdentity, inv_mul_cancel, oneIdentity_18]

theorem idealConditionLogBound (hg : IdealCondition_9 I (g - logBound_4 H u₀)) {a : Fin n → O} (ha : ∀ i, a i ∈ I) :
    IdealCondition_9 I (inverseUnivFilter H Λ g a - logBound_4 H u₀) := by
  set k := singleProdProd H (Ring.inverse 2) (univFilter_71 H Λ) a
  set k' := singleProdProd H (Ring.inverse 2) (univFilter_71 H Λ).reverse (-a)
  have h1 : IdealCondition_9 I (k - 1) := idealCondition_45 _ ha
  have h2 : IdealCondition_9 I (k' - 1) := idealCondition_45 _ fun i => neg_mem (ha i)
  rw [inverseUnivFilter, show k * g * k' - logBound_4 H u₀ = (k - 1) * g * k' + (g - logBound_4 H u₀) * k' + logBound_4 H u₀ * (k' - 1) by noncomm_ring]
  exact idealCondition_33 (idealCondition_33 (idealCondition_29 (idealCondition_29 h1)) (idealCondition_29 hg)) (idealCondition_32 h2)

theorem idealConditionGtSingle_2 (hg : IdealCondition_9 I (g - logBound_4 H u₀)) {m : ℕ} {a b : Fin n → O} (ha : ∀ i, a i ∈ I) (hb : ∀ i, b i ∈ I)
    (hab : ∀ i, a i - b i ∈ I ^ m) :
    IdealCondition_9 (I ^ (m + 1)) (inverseUnivFilter H Λ g a - inverseUnivFilter H Λ g b - (((univFilter_71 H Λ).map fun j => (a j - b j) • ad H.L O (Pi.single j 1)).sum * logBound_4 H u₀ -
      logBound_4 H u₀ * ((univFilter_71 H Λ).map fun j => (a j - b j) • ad H.L O (Pi.single j 1)).sum)) := by
  set S := ((univFilter_71 H Λ).map fun j => (a j - b j) • ad H.L O (Pi.single j 1)).sum
  set isNonarchimedeanFactorial := singleProdProd H (Ring.inverse 2) (univFilter_71 H Λ) a
  set cardFactorial := singleProdProd H (Ring.inverse 2) (univFilter_71 H Λ) b
  set ka' := singleProdProd H (Ring.inverse 2) (univFilter_71 H Λ).reverse (-a)
  set kb' := singleProdProd H (Ring.inverse 2) (univFilter_71 H Λ).reverse (-b)
  set t₀ := logBound_4 H u₀
  have hS : IdealCondition_9 (I ^ m) S := idealConditionSum fun M hM => by
    obtain ⟨j, -, rfl⟩ := List.mem_map.1 hM
    exact idealCondition_30 (hab j) _
  have d1 : IdealCondition_9 (I ^ (m + 1)) (isNonarchimedeanFactorial - cardFactorial - S) := idealConditionGtSingle _ ha hb hab
  have d2 : IdealCondition_9 (I ^ (m + 1)) (ka' - kb' - -S) := by
    have := idealConditionGtSingle (h2 := Ring.inverse 2) (H := H) (univFilter_71 H Λ).reverse (a := -a) (b := -b) (fun i => neg_mem (ha i))
      (fun i => neg_mem (hb i)) (fun i => by rw [Pi.neg_apply, Pi.neg_apply, neg_sub_neg]; rw [← neg_sub]; exact neg_mem (hab i))
    rwa [singleIdentity_134, List.map_reverse, List.sum_reverse] at this
  have hD : IdealCondition_9 (I ^ m) (ka' - kb') := by
    rw [show ka' - kb' = (ka' - kb' - -S) + -S by abel]
    exact idealCondition_33 (idealCondition_47 (Ideal.pow_le_pow_right m.le_succ) d2) (by
      rw [← zero_sub]; exact idealCondition_43 idealCondition_26 hS)
  have hKaEqNegMem : IdealCondition_9 I (ka' - 1) := idealCondition_45 _ fun i => neg_mem (ha i)
  have hkbImpl : IdealCondition_9 I (cardFactorial - 1) := idealCondition_45 _ hb
  rw [inverseUnivFilter, inverseUnivFilter]
  rw [show isNonarchimedeanFactorial * g * ka' - cardFactorial * g * kb' - (S * t₀ - t₀ * S) = (isNonarchimedeanFactorial - cardFactorial - S) * g * ka' + S * (g - t₀) * ka' +
      S * t₀ * (ka' - 1) + (cardFactorial - 1) * g * (ka' - kb') + (g - t₀) * (ka' - kb') + t₀ * (ka' - kb' - -S) by noncomm_ring]
  refine idealCondition_33 (idealCondition_33 (idealCondition_33 (idealCondition_33 (idealCondition_33 ?_ ?_) ?_) ?_) ?_) (idealCondition_32 d2)
  · exact idealCondition_29 (idealCondition_29 d1)
  · rw [pow_succ]; exact idealCondition_29 (idealCondition_44 hS hg)
  · rw [pow_succ]; exact idealCondition_44 (idealCondition_29 hS) hKaEqNegMem
  · rw [pow_succ']; exact idealCondition_44 (idealCondition_29 hkbImpl) hD
  · rw [pow_succ']; exact idealCondition_44 hg hD

theorem jEqI {i j : Fin n} (hi : H.wt i ≠ 0) (h : H.wt j + H.wt (op i) = 0) (hopImpl : H.wt i + H.wt (op i) = 0) : j = i :=
  H.one j i (by rw [eq_neg_of_add_eq_zero_left h, eq_neg_of_add_eq_zero_left hopImpl]) (by
    rw [eq_neg_of_add_eq_zero_left h, ← eq_neg_of_add_eq_zero_left hopImpl]; exact hi)

theorem logBoundEqMul (hopImpl : ∀ i, H.wt i + H.wt (op i) = 0) {i : Fin n}
    (d : Fin n → O) (hiL : i ∈ univFilter_71 H Λ) :
    ((logBound_4 H u₀⁻¹ * (((univFilter_71 H Λ).map fun j => d j • ad H.L O (Pi.single j 1)).sum * logBound_4 H u₀ -
      logBound_4 H u₀ * ((univFilter_71 H Λ).map fun j => d j • ad H.L O (Pi.single j 1)).sum)) * ad H.L O (Pi.single (op i) 1)).trace =
      d i * ((((subMemSubmodule u₀⁻¹ (H.wt i) : Oˣ) : O) - 1) * PureShimura.isKillingDistinct H.L O i (op i)) := by
  classical
  have hi0Impl : H.wt i ≠ 0 := ((univFilterIff_2 H Λ i).1 hiL).1
  have e1 : ∀ j, logBound_4 H u₀⁻¹ * (ad H.L O (Pi.single j 1) * logBound_4 H u₀) = ((subMemSubmodule u₀⁻¹ (H.wt j) : Oˣ) : O) • ad H.L O (Pi.single j 1) := by
    intro j
    rw [← mul_assoc, logBoundEqSingle, smul_mul_assoc, mul_assoc, logBoundEqOne_2, mul_one]
  have e2 : ∀ j, ((logBound_4 H u₀⁻¹ * (ad H.L O (Pi.single j 1) * logBound_4 H u₀ - logBound_4 H u₀ * ad H.L O (Pi.single j 1))) *
      ad H.L O (Pi.single (op i) 1)).trace = (((subMemSubmodule u₀⁻¹ (H.wt j) : Oˣ) : O) - 1) * PureShimura.isKillingDistinct H.L O j (op i) := by
    intro j
    rw [mul_sub, e1, ← mul_assoc, logBoundEqOne_2, one_mul, sub_mul, trace_sub, smul_mul_assoc, trace_smul, singleIdentity_148,
      smul_eq_mul]
    ring
  simp only [univFilter_71, Finset.sum_map_toList]
  rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_mul, trace_sum]
  rw [Finset.sum_eq_single i]
  · rw [show d i • ad H.L O (Pi.single i 1) * logBound_4 H u₀ - logBound_4 H u₀ * (d i • ad H.L O (Pi.single i 1)) =
      d i • (ad H.L O (Pi.single i 1) * logBound_4 H u₀ - logBound_4 H u₀ * ad H.L O (Pi.single i 1)) by
        rw [smul_sub, smul_mul_assoc, mul_smul_comm], mul_smul_comm, smul_mul_assoc, trace_smul, e2, smul_eq_mul]
  · intro j _ hj
    rw [show d j • ad H.L O (Pi.single j 1) * logBound_4 H u₀ - logBound_4 H u₀ * (d j • ad H.L O (Pi.single j 1)) =
      d j • (ad H.L O (Pi.single j 1) * logBound_4 H u₀ - logBound_4 H u₀ * ad H.L O (Pi.single j 1)) by
        rw [smul_sub, smul_mul_assoc, mul_smul_comm], mul_smul_comm, smul_mul_assoc, trace_smul, e2, smul_eq_mul,
      valueEqZero_1311 (fun h => hj (jEqI hi0Impl h (hopImpl i))), mul_zero, mul_zero]
  · intro h; exact absurd (by simpa using (univFilterIff_2 H Λ i).1 hiL) h
end kaInProof_2

section kaInProof
open PureShimura.L PureShimura.ChevalleyGroups.SumReverseKaTheory
variable {H : SingleSubmoduleSpanCoprimeData n l} {Λ : LtImpl l} {u₀ : Fin l → Oˣ} {g : FlipCondition n O} {op : Fin n → Fin n} {I : Ideal O}

theorem univFilterEqZero [IsAdicComplete I O] (hopImpl : ∀ i, H.wt i + H.wt (op i) = 0)
    (hκ : ∀ i, H.wt i ≠ 0 → IsUnit (PureShimura.isKillingDistinct H.L O i (op i)))
    (hχ : ∀ i, H.wt i ≠ 0 → H.wt i ∈ Λ → IsUnit (((subMemSubmodule u₀⁻¹ (H.wt i) : Oˣ) : O) - 1))
    (hg : IdealCondition_9 I (g - logBound_4 H u₀)) :
    ∃ L : Fin n → O, (∀ i, L i ∈ I) ∧ ∀ i ∈ univFilter_71 H Λ,
      ((logBound_4 H u₀⁻¹ * inverseUnivFilter H Λ g L - 1) * ad H.L O (Pi.single (op i) 1)).trace = 0 := by
  classical
  have hz : ∀ M : FlipCondition n O, logBound_4 H u₀⁻¹ * M - 1 = logBound_4 H u₀⁻¹ * (M - logBound_4 H u₀) := fun M => by rw [mul_sub, logBoundEqOne_2]
  have hIMembership : ∀ a : Fin n → O, (∀ i, a i ∈ I) → ∀ i, inverseInProof_3 H Λ u₀ g op a i ∈ I := by
    intro a ha i
    simp only [inverseInProof_3]
    split_ifs with hi
    · refine I.sub_mem (ha i) (I.mul_mem_left _ (I.mul_mem_left _ ?_))
      rw [hz]
      exact traceMemJ (idealCondition_29 (idealCondition_32 (idealConditionLogBound hg ha)))
    · exact I.zero_mem
  have hCoeffMemSubring : ∀ (m : ℕ) (a b : Fin n → O), (∀ i, a i ∈ I) → (∀ i, b i ∈ I) → (∀ i, a i - b i ∈ I ^ m) →
      ∀ i, inverseInProof_3 H Λ u₀ g op a i - inverseInProof_3 H Λ u₀ g op b i ∈ I ^ (m + 1) := by
    intro m a b ha hb hab i
    simp only [inverseInProof_3]
    split_ifs with hi
    · have hR := idealConditionGtSingle_2 (Λ := Λ) hg ha hb hab
      have hlinImpl := logBoundEqMul (Λ := Λ) (u₀ := u₀) hopImpl (fun j => a j - b j) ((univFilterIff_2 H Λ i).2 hi)
      beta_reduce at hlinImpl
      have hr := traceMemJ (idealCondition_29 (N := ad H.L O (Pi.single (op i) 1)) (idealCondition_32 (M := logBound_4 H u₀⁻¹) hR))
      set χ := ((subMemSubmodule u₀⁻¹ (H.wt i) : Oˣ) : O)
      set κ := PureShimura.isKillingDistinct H.L O i (op i)
      have key : inverseLogBound H u₀ op (inverseUnivFilter H Λ g a) i - inverseLogBound H u₀ op (inverseUnivFilter H Λ g b) i = Ring.inverse κ *
          (((logBound_4 H u₀⁻¹ * (inverseUnivFilter H Λ g a - inverseUnivFilter H Λ g b - (((univFilter_71 H Λ).map fun j => (a j - b j) • ad H.L O (Pi.single j 1)).sum * logBound_4 H u₀ -
            logBound_4 H u₀ * ((univFilter_71 H Λ).map fun j => (a j - b j) • ad H.L O (Pi.single j 1)).sum))) * ad H.L O (Pi.single (op i) 1)).trace +
            (a i - b i) * ((χ - 1) * κ)) := by
        rw [← hlinImpl]
        simp only [inverseLogBound, mul_sub, sub_mul, trace_sub]
        ring
      have e : a i - Ring.inverse (χ - 1) * inverseLogBound H u₀ op (inverseUnivFilter H Λ g a) i -
          (b i - Ring.inverse (χ - 1) * inverseLogBound H u₀ op (inverseUnivFilter H Λ g b) i) =
          -(Ring.inverse (χ - 1) * Ring.inverse κ) * ((logBound_4 H u₀⁻¹ * (inverseUnivFilter H Λ g a - inverseUnivFilter H Λ g b -
            (((univFilter_71 H Λ).map fun j => (a j - b j) • ad H.L O (Pi.single j 1)).sum * logBound_4 H u₀ -
            logBound_4 H u₀ * ((univFilter_71 H Λ).map fun j => (a j - b j) • ad H.L O (Pi.single j 1)).sum))) * ad H.L O (Pi.single (op i) 1)).trace +
          (a i - b i) * (1 - (Ring.inverse (χ - 1) * (χ - 1)) * (Ring.inverse κ * κ)) := by
        linear_combination (-Ring.inverse (χ - 1)) * key
      rw [e, Ring.inverse_mul_cancel _ (hχ i hi.1 hi.2), Ring.inverse_mul_cancel _ (hκ i hi.1), mul_one, sub_self, mul_zero, add_zero]
      exact Ideal.mul_mem_left _ _ hr
    · simp
  obtain ⟨L, hL, hfix⟩ := lIdentity_22 I (inverseInProof_3 H Λ u₀ g op) hIMembership hCoeffMemSubring
  refine ⟨L, hL, fun i hi => ?_⟩
  have hi' := (univFilterIff_2 H Λ i).1 hi
  have h0 := congrFun hfix i
  simp only [inverseInProof_3, hi', ne_eq, not_false_eq_true, and_self, if_true, sub_eq_self] at h0
  have h1 : inverseLogBound H u₀ op (inverseUnivFilter H Λ g L) i = 0 := by
    have := congrArg ((((subMemSubmodule u₀⁻¹ (H.wt i) : Oˣ) : O) - 1) * ·) h0
    simpa only [mul_zero, ← mul_assoc, Ring.mul_inverse_cancel _ (hχ i hi'.1 hi'.2), one_mul] using this
  have h2 := congrArg (PureShimura.isKillingDistinct H.L O i (op i) * ·) h1
  simpa only [inverseLogBound, mul_zero, ← mul_assoc, Ring.mul_inverse_cancel _ (hκ i hi'.1), one_mul] using h2
end kaInProof

section kaInProof_4
open PureShimura.L PureShimura.ChevalleyGroups.SumReverseKaTheory
variable {H : SingleSubmoduleSpanCoprimeData n l} {Λ : LtImpl l} {I : Ideal O}

theorem existsBaseSingle (σ : Std H) : ∃ tendstoGtAtTop_2 : Fin n → Fin l → ℤ, ∀ j, H.wt j = 0 → ∀ a, H.L.c j a a = H.wt a ⬝ᵥ tendstoGtAtTop_2 j := by
  choose b hb using σ.base.1
  refine ⟨fun j k => H.L.c j (b k) (b k), fun j hj a => ?_⟩
  obtain ⟨t, ht⟩ := σ.natDegreeNeEval (y := (Pi.single j 1 : MatrixMvPolynomialCondition n ℝ)) (fun i hi => by
    rw [Pi.single_apply, if_neg (fun e : i = j => hi (by rw [e]; exact hj))])
  have hd : ∀ a, ((H.L.c j a a : ℤ) : ℝ) = ∑ k, (H.wt a k : ℝ) * t k := fun a => by
    have := congrFun (congrFun ht a) a
    rw [derivativeEqCoeff, Matrix.map_apply] at this
    rw [this]; simp [ringHomEqSupport, dotProduct]
  have mulIdentity_19 : ∀ k, t k = ((H.L.c j (b k) (b k) : ℤ) : ℝ) := fun k => by
    rw [hd, hb]; simp [Pi.single_apply]
  apply Int.cast_injective (α := ℝ)
  rw [hd]; simp [dotProduct, mulIdentity_19]

theorem powMemMul_21 {J : Ideal O} {τ : O} (hτ : τ ∈ J) (v : Oˣ) (hvImpl : (v : O) = 1 + τ) (z : ℤ) :
    ((v ^ z : Oˣ) : O) - (1 + (z : O) * τ) ∈ J * J := by
  have hB : ((v⁻¹ : Oˣ) : O) * (1 + τ) = 1 := by rw [← hvImpl, Units.inv_mul]
  have hB2 : ((v⁻¹ : Oˣ) : O) - (1 - τ) = ((v⁻¹ : Oˣ) : O) * (τ * τ) := by linear_combination (1 - τ) * hB
  have hdiagInProof : τ * τ ∈ J * J := Ideal.mul_mem_mul hτ hτ
  induction z using Int.induction_on with
  | zero => simp
  | succ k ih =>
    rw [_root_.zpow_add_one, Units.val_mul, hvImpl]
    convert_to (((v ^ (k : ℤ) : Oˣ) : O) - (1 + ((k : ℤ) : O) * τ)) * (1 + τ) + ((k : ℤ) : O) * (τ * τ) ∈ J * J using 1
    · push_cast; ring
    exact add_mem (Ideal.mul_mem_right _ _ ih) (Ideal.mul_mem_left _ _ hdiagInProof)
  | pred k ih =>
    rw [_root_.zpow_sub_one, Units.val_mul]
    convert_to (((v ^ (-(k : ℤ)) : Oˣ) : O) - (1 + ((-(k : ℤ) : ℤ) : O) * τ)) * ((v⁻¹ : Oˣ) : O) +
      (1 - (k : O) * τ) * (((v⁻¹ : Oˣ) : O) - (1 - τ)) + (k : O) * (τ * τ) ∈ J * J using 1
    · push_cast; ring
    rw [hB2]
    exact add_mem (add_mem (Ideal.mul_mem_right _ _ ih) (Ideal.mul_mem_left _ _ (Ideal.mul_mem_left _ _ hdiagInProof)))
      (Ideal.mul_mem_left _ _ hdiagInProof)

theorem sumMemMul_3 {J : Ideal O} {τ : Fin l → O} (hτ : ∀ k, τ k ∈ J) (v : Fin l → Oˣ) (hvImpl : ∀ k, (v k : O) = 1 + τ k)
    (z : Fin l → ℤ) : ((subMemSubmodule v z : Oˣ) : O) - (1 + ∑ k, (z k : O) * τ k) ∈ J * J := by
  classical
  have : ∀ s : Finset (Fin l), ((∏ k ∈ s, v k ^ z k : Oˣ) : O) - (1 + ∑ k ∈ s, (z k : O) * τ k) ∈ J * J := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert k s hk ih =>
      rw [Finset.prod_insert hk, Finset.sum_insert hk, Units.val_mul]
      have hb : ∑ k ∈ s, (z k : O) * τ k ∈ J := Ideal.sum_mem _ fun k _ => Ideal.mul_mem_left _ _ (hτ k)
      convert_to (((v k ^ z k : Oˣ) : O) - (1 + (z k : O) * τ k)) * ((∏ k ∈ s, v k ^ z k : Oˣ) : O) +
        (1 + (z k : O) * τ k) * (((∏ k ∈ s, v k ^ z k : Oˣ) : O) - (1 + ∑ k ∈ s, (z k : O) * τ k)) +
        ((z k : O) * τ k) * (∑ k ∈ s, (z k : O) * τ k) ∈ J * J using 1
      · ring
      exact add_mem (add_mem (Ideal.mul_mem_right _ _ (powMemMul_21 (hτ k) (v k) (hvImpl k) (z k))) (Ideal.mul_mem_left _ _ ih))
        (Ideal.mul_mem_mul (Ideal.mul_mem_left _ _ (hτ k)) hb)
  exact this Finset.univ

theorem logBoundEqDiagonal (v : Fin l → Oˣ) : logBound_4 H v - 1 = diagonal fun a => ((subMemSubmodule v (H.wt a) : Oˣ) : O) - 1 := by
  rw [logBound_4, ← diagonal_one, diagonal_sub]

theorem singleEqMul_9 {op : Fin n → Fin n} (hopImpl : ∀ i, H.wt i + H.wt (op i) = 0) {i : Fin n} (hi : H.wt i ≠ 0) (w : MatrixMvPolynomialCondition n O) :
    (ad H.L O w * ad H.L O (Pi.single (op i) 1)).trace = w i * PureShimura.isKillingDistinct H.L O i (op i) := by
  classical
  rw [singleIdentity_3, Finset.sum_mul, trace_sum, Finset.sum_eq_single i]
  · rw [smul_mul_assoc, trace_smul, singleIdentity_148, smul_eq_mul]
  · intro j _ hj
    rw [smul_mul_assoc, trace_smul, singleIdentity_148, valueEqZero_1311 (fun h => hj (jEqI hi h (hopImpl i))), smul_zero]
  · simp

theorem existsLamSubmoduleIdealCondition [IsAdicComplete I O] (γ : StdIsUnitSepKaData H O) {op : Fin n → Fin n} (hopImpl : ∀ i, H.wt i + H.wt (op i) = 0)
    (hκ : ∀ i, H.wt i ≠ 0 → IsUnit (PureShimura.isKillingDistinct H.L O i (op i))) {u₀ : Fin l → Oˣ} {M : FlipCondition n O}
    (hM : M ∈ G H Λ (⊤ : Subring O))
    (htrImpl : ∀ i ∈ univFilter_71 H Λ, ((logBound_4 H u₀⁻¹ * M - 1) * ad H.L O (Pi.single (op i) 1)).trace = 0)
    {m : ℕ} {u₁ : Fin l → Oˣ} (h1 : IdealCondition_9 I (logBound_4 H u₁ - logBound_4 H u₀)) (h2 : IdealCondition_9 (I ^ (m + 1)) (M - logBound_4 H u₁)) :
    ∃ lamSubmodule : Fin l → Oˣ, IdealCondition_9 I (logBound_4 H lamSubmodule - logBound_4 H u₀) ∧ IdealCondition_9 (I ^ (m + 1 + 1)) (M - logBound_4 H lamSubmodule) := by
  classical
  set J := I ^ (m + 1) with hJImpl
  have hJI : J ≤ I := Ideal.pow_le_self (Nat.succ_ne_zero m)
  have hJJ : J * J ≤ I ^ (m + 1 + 1) := by rw [hJImpl, ← pow_add]; exact Ideal.pow_le_pow_right (by omega)
  set N := logBound_4 H u₁⁻¹ * M with hN
  set Y := N - 1 with hAlgebraMapEqAeval
  have hMN : M = logBound_4 H u₁ * N := by rw [hN, ← mul_assoc, logBoundEqOne, one_mul]
  have hNLePow_3 : N = 1 + Y := by rw [hAlgebraMapEqAeval]; abel
  have hMulBound_25 : N ∈ G H Λ (⊤ : Subring O) := mul_mem (gMembership (logBoundMemSubring _)) hM
  have hY : IdealCondition_9 J Y := by
    rw [show Y = logBound_4 H u₁⁻¹ * (M - logBound_4 H u₁) by rw [hAlgebraMapEqAeval, hN, mul_sub, logBoundEqOne_2]]
    exact idealCondition_32 h2
  have hCoeffEqZero : MvPolynomialIsHomogeneousCondition H.L N := logBoundDiagonal γ.toTwoFamGenSymData hMulBound_25
  have hd : ∀ j, IdealCondition_9 (J * J) (ad H.L O (Y *ᵥ Pi.single j 1) - (Y * ad H.L O (Pi.single j 1) - ad H.L O (Pi.single j 1) * Y)) := by
    intro j
    have hN1 := hCoeffEqZero (Pi.single j 1)
    rw [hNLePow_3, add_mulVec, one_mulVec, addIdentity_2] at hN1
    rw [show ad H.L O (Y *ᵥ Pi.single j 1) - (Y * ad H.L O (Pi.single j 1) - ad H.L O (Pi.single j 1) * Y) =
      -((1 + Y) * ad H.L O (Pi.single j 1) - (ad H.L O (Pi.single j 1) + ad H.L O (Y *ᵥ Pi.single j 1)) * (1 + Y)) -
        ad H.L O (Y *ᵥ Pi.single j 1) * Y by noncomm_ring, hN1, sub_self, neg_zero, zero_sub, ← zero_sub]
    exact idealCondition_43 idealCondition_26 (idealCondition_44 (idealCondition_25 (mulVecDotProduct_7 hY _)) hY)
  obtain ⟨w, hw, hMulEqAevalIdentity⟩ := existsIdealCondition γ.toTwoFamGenSymData hY hd
  have hIdealConditionIdentity_2 : IdealCondition_9 (I ^ (m + 1 + 1)) (Y - ad H.L O w) := idealCondition_47 hJJ hMulEqAevalIdentity
  have hd1Impl : IdealCondition_9 I (logBound_4 H (u₀⁻¹ * u₁) - 1) := by
    rw [show logBound_4 H (u₀⁻¹ * u₁) - 1 = logBound_4 H u₀⁻¹ * (logBound_4 H u₁ - logBound_4 H u₀) by rw [mul_sub, logBoundEqOne_2, logBoundIdentity]]
    exact idealCondition_32 h1
  have hwr : ∀ i, H.wt i ≠ 0 → w i ∈ I ^ (m + 1 + 1) := by
    intro i hi
    have hRev_3 : H.wt (op i) ≠ 0 := fun e => hi (by simpa [e] using hopImpl i)
    by_cases hΛ : H.wt i ∈ Λ
    · have h0 := htrImpl i ((univFilterIff_2 H Λ i).2 ⟨hi, hΛ⟩)
      set E := ad H.L O (Pi.single (op i) 1)
      have e1 : logBound_4 H u₀⁻¹ * M - 1 = (logBound_4 H (u₀⁻¹ * u₁) - 1) + (logBound_4 H (u₀⁻¹ * u₁) - 1) * Y + (Y - ad H.L O w) + ad H.L O w := by
        rw [hMN, hNLePow_3, ← logBoundIdentity]; noncomm_ring
      rw [e1, add_mul, add_mul, add_mul, trace_add, trace_add, trace_add, singleEqMul_9 hopImpl hi] at h0
      rw [logBoundEqDiagonal (H := H) (u₀⁻¹ * u₁), diagonalEqZero_4 hRev_3, zero_add] at h0
      rw [← logBoundEqDiagonal (H := H) (u₀⁻¹ * u₁)] at h0
      have hx : w i * PureShimura.isKillingDistinct H.L O i (op i) ∈ I ^ (m + 1 + 1) := by
        rw [show w i * PureShimura.isKillingDistinct H.L O i (op i) = -(((logBound_4 H (u₀⁻¹ * u₁) - 1) * Y * E).trace + ((Y - ad H.L O w) * E).trace) by
          linear_combination h0]
        refine neg_mem (add_mem ?_ (traceMemJ (idealCondition_29 hIdealConditionIdentity_2)))
        rw [show m + 1 + 1 = 1 + (m + 1) by omega, pow_add, pow_one]
        exact traceMemJ (idealCondition_29 (idealCondition_44 hd1Impl hY))
      rw [show w i = w i * PureShimura.isKillingDistinct H.L O i (op i) * Ring.inverse (PureShimura.isKillingDistinct H.L O i (op i)) by
        rw [mul_assoc, Ring.mul_inverse_cancel _ (hκ i hi), mul_one]]
      exact Ideal.mul_mem_right _ _ hx
    · obtain ⟨mm, ν, cr⟩ := γ.hasFDerivAtIdentity.arithmeticActionIdentity_3 hi (hopImpl i)
      obtain ⟨a, ha⟩ := mid cr
      have hwa : H.wt a = H.wt i + H.wt (op i) := H.grImpl i (op i) a ha
      have hsh : Y ∈ submoduleInProof_7 H O Λ := sub_mem (gMemSubmodule hMulBound_25) (by rw [← diagonal_one]; exact diagonalMemSubmodule_2 (zero_mem Λ) _)
      have hLamIdentity : Y a (op i) = 0 := hsh a (op i) (by rw [hwa, add_sub_cancel_right]; exact hΛ)
      have hNegZeroIdentity : ad H.L O w a (op i) = w i * (H.L.c i a (op i) : O) := by
        rw [sumIdentity_712, Finset.sum_eq_single i]
        · intro k _ hk
          have : H.L.c k a (op i) = 0 := by
            by_contra hc
            have e := H.grImpl k (op i) a hc
            rw [hwa] at e
            exact hk (H.one k i (add_right_cancel e).symm (by rw [(add_right_cancel e).symm]; exact hi))
          rw [this, Int.cast_zero, mul_zero]
        · simp
      have hx := hIdealConditionIdentity_2 a (op i)
      rw [Matrix.sub_apply, hLamIdentity, hNegZeroIdentity, zero_sub] at hx
      have hu := γ.str i a (op i) ha
      rw [show w i = -(-(w i * (H.L.c i a (op i) : O))) * Ring.inverse ((H.L.c i a (op i) : ℤ) : O) by
        rw [neg_neg, mul_assoc, Ring.mul_inverse_cancel _ hu, mul_one]]
      exact Ideal.mul_mem_right _ _ (neg_mem hx)
  obtain ⟨tendstoGtAtTop_2, htzImpl⟩ := existsBaseSingle γ.hasFDerivAtIdentity
  set isWeightedHomogeneousIffFilter : MatrixMvPolynomialCondition n O := fun j => if H.wt j = 0 then w j else 0 with derivationInProof_133
  have hSubalgebraConditionIdentity_3 : SubalgebraCondition_18 J isWeightedHomogeneousIffFilter := fun j => by
    simp only [derivationInProof_133]; split_ifs
    · exact hw j
    · exact J.zero_mem
  have hByIdentity_336 : SubalgebraCondition_18 (I ^ (m + 1 + 1)) (w - isWeightedHomogeneousIffFilter) := fun j => by
    simp only [derivationInProof_133, Pi.sub_apply]; split_ifs with hj
    · rw [sub_self]; exact zero_mem _
    · rw [sub_zero]; exact hwr j hj
  set τ : Fin l → O := fun k => ∑ j, isWeightedHomogeneousIffFilter j * (tendstoGtAtTop_2 j k : O) with matrixInProof_982
  have hτ : ∀ k, τ k ∈ J := fun k => Ideal.sum_mem _ fun j _ => J.mul_mem_right _ (hSubalgebraConditionIdentity_3 j)
  have sumBound : ad H.L O isWeightedHomogeneousIffFilter = diagonal fun a => ∑ k, (H.wt a k : O) * τ k := by
    ext a b
    rw [sumIdentity_712, diagonal_apply]
    split_ifs with hab
    · subst hab
      have : ∀ j, isWeightedHomogeneousIffFilter j * (H.L.c j a a : O) = ∑ k, (H.wt a k : O) * (isWeightedHomogeneousIffFilter j * (tendstoGtAtTop_2 j k : O)) := fun j => by
        by_cases hj : H.wt j = 0
        · rw [htzImpl j hj a]; simp only [dotProduct]; push_cast; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring
        · simp [derivationInProof_133, hj]
      rw [Finset.sum_congr rfl fun j _ => this j, Finset.sum_comm]
      simp only [matrixInProof_982, Finset.mul_sum]
    · refine Finset.sum_eq_zero fun j _ => ?_
      by_cases hj : H.wt j = 0
      · rw [valueEqZero_1421 hj hab, Int.cast_zero, mul_zero]
      · simp [derivationInProof_133, hj]
  have hjacImpl : I ≤ (⊥ : Ideal O).jacobson := IsAdicComplete.le_jacobson_bot I
  let v : Fin l → Oˣ := fun k => (Ideal.mem_jacobson_bot.1 (hjacImpl (hJI (hτ k))) 1).unit
  have hvImpl : ∀ k, (v k : O) = 1 + τ k := fun k => by simp [v, add_comm]
  have cardLeOfAddLeRight : IdealCondition_9 (J * J) (logBound_4 H v - (1 + ad H.L O isWeightedHomogeneousIffFilter)) := by
    rw [sumBound, ← diagonal_one, diagonal_add, logBound_4, diagonal_sub]
    intro a b
    rw [diagonal_apply]
    split_ifs with hab
    · exact sumMemMul_3 hτ v hvImpl (H.wt a)
    · exact (J * J).zero_mem
  refine ⟨u₁ * v, ?_, ?_⟩
  · rw [← logBoundIdentity, show logBound_4 H u₁ * logBound_4 H v - logBound_4 H u₀ = logBound_4 H u₁ * ((logBound_4 H v - (1 + ad H.L O isWeightedHomogeneousIffFilter)) + ad H.L O isWeightedHomogeneousIffFilter) + (logBound_4 H u₁ - logBound_4 H u₀) by
      noncomm_ring]
    exact idealCondition_33 (idealCondition_32 (idealCondition_33 (idealCondition_47 (le_trans Ideal.mul_le_right hJI) cardLeOfAddLeRight)
      (idealCondition_47 hJI (idealCondition_25 hSubalgebraConditionIdentity_3)))) h1
  · rw [← logBoundIdentity, hMN, hNLePow_3]
    rw [show logBound_4 H u₁ * (1 + Y) - logBound_4 H u₁ * logBound_4 H v = logBound_4 H u₁ * ((Y - ad H.L O w) + ad H.L O (w - isWeightedHomogeneousIffFilter) - (logBound_4 H v - (1 + ad H.L O isWeightedHomogeneousIffFilter))) by
      rw [subIdentity]; noncomm_ring]
    exact idealCondition_32 (idealCondition_43 (idealCondition_33 hIdealConditionIdentity_2 (idealCondition_25 hByIdentity_336)) (idealCondition_47 hJJ cardLeOfAddLeRight))
end kaInProof_4

section kaInProof_5
open PureShimura.L PureShimura.ChevalleyGroups.SumReverseKaTheory
variable {H : SingleSubmoduleSpanCoprimeData n l} {Λ : LtImpl l} {I : Ideal O}

theorem subringEqMul_7 [IsAdicComplete I O] (γ : StdIsUnitSepKaData H O) {op : Fin n → Fin n} (hopImpl : ∀ i, H.wt i + H.wt (op i) = 0)
    (hκ : ∀ i, H.wt i ≠ 0 → IsUnit (PureShimura.isKillingDistinct H.L O i (op i))) (t₀ : FlipCondition n O) (ht₀ : t₀ ∈ T H (⊤ : Subring O))
    (hreg : ∀ i, H.wt i ≠ 0 → H.wt i ∈ Λ → IsUnit (t₀ i i - 1)) (g : FlipCondition n O) (hDerivativeIdentity_2 : g ∈ G H Λ (⊤ : Subring O))
    (hcg : ForAllDataStdCondition I g t₀) : ∃ k ∈ G H Λ (⊤ : Subring O), ∃ t ∈ T H (⊤ : Subring O), ForAllDataStdCondition I k 1 ∧ k * g = t * k := by
  classical
  obtain ⟨u₀, -, rfl⟩ := coeffIff.1 ht₀
  have hχ : ∀ i, H.wt i ≠ 0 → H.wt i ∈ Λ → IsUnit (((subMemSubmodule u₀⁻¹ (H.wt i) : Oˣ) : O) - 1) := by
    intro i hi hΛ
    have h := hreg i hi hΛ
    simp only [logBound_4, diagonal_apply_eq] at h
    have e : ((subMemSubmodule u₀⁻¹ (H.wt i) : Oˣ) : O) * ((subMemSubmodule u₀ (H.wt i) : Oˣ) : O) = 1 := by
      rw [← Units.val_mul, ← mulIdentity_225, inv_mul_cancel]; simp [subMemSubmodule]
    rw [show ((subMemSubmodule u₀⁻¹ (H.wt i) : Oˣ) : O) - 1 = -(((subMemSubmodule u₀⁻¹ (H.wt i) : Oˣ) : O) * (((subMemSubmodule u₀ (H.wt i) : Oˣ) : O) - 1)) by
      linear_combination e]
    exact ((Units.isUnit _).mul h).neg
  have hg : IdealCondition_9 I (g - logBound_4 H u₀) := hcg
  obtain ⟨L, hL, htrImpl⟩ := univFilterEqZero (Λ := Λ) hopImpl hκ hχ hg
  have hsL : ∀ i ∈ univFilter_71 H Λ, H.wt i ≠ 0 ∧ H.wt i ∈ Λ := fun i hi => (univFilterIff_2 H Λ i).1 hi
  have hMemReverseDistinct : ∀ i ∈ (univFilter_71 H Λ).reverse, H.wt i ≠ 0 ∧ H.wt i ∈ Λ := fun i hi => hsL i (List.mem_reverse.1 hi)
  set k := singleProdProd H (Ring.inverse 2) (univFilter_71 H Λ) L
  set k' := singleProdProd H (Ring.inverse 2) (univFilter_71 H Λ).reverse (-L)
  have hkkImpl : k * k' = 1 := inverseEqOne γ.toTwoFamGenSymData _ (fun i hi => (hsL i hi).1) L
  have hMulEqMulEqOneComm : k' * k = 1 := by
    have := inverseEqOne γ.toTwoFamGenSymData (univFilter_71 H Λ).reverse (fun i hi => (hMemReverseDistinct i hi).1) (-L)
    rwa [List.reverse_reverse, neg_neg] at this
  have hM : inverseUnivFilter H Λ g L ∈ G H Λ (⊤ : Subring O) := mul_mem (mul_mem (inverseMemSubring _ hsL L) hDerivativeIdentity_2) (inverseMemSubring _ hMemReverseDistinct (-L))
  have binaryPolynomialLam : ∀ m : ℕ, ∃ u₁ : Fin l → Oˣ, IdealCondition_9 I (logBound_4 H u₁ - logBound_4 H u₀) ∧ IdealCondition_9 (I ^ (m + 1)) (inverseUnivFilter H Λ g L - logBound_4 H u₁) := by
    intro m
    induction m with
    | zero => exact ⟨u₀, by rw [sub_self]; exact idealCondition_26, by rw [zero_add, pow_one]; exact idealConditionLogBound hg hL⟩
    | succ m ih =>
      obtain ⟨u₁, h1, h2⟩ := ih
      exact existsLamSubmoduleIdealCondition γ hopImpl hκ hM htrImpl h1 h2
  have hmodImpl : ∀ (J : Ideal O) (x z : O), x ≡ z [SMOD (J • ⊤ : Submodule O O)] ↔ x - z ∈ J := by
    intro J x z
    rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top]
  have hoff : ∀ a b, a ≠ b → inverseUnivFilter H Λ g L a b = 0 := by
    intro a b hab
    refine IsHausdorff.haus' (I := I) _ fun m => (hmodImpl _ _ _).2 ?_
    obtain ⟨u₁, -, h2⟩ := binaryPolynomialLam m
    have := h2 a b
    rw [Matrix.sub_apply, logBound_4, diagonal_apply_ne _ hab, sub_zero] at this
    rw [sub_zero]
    exact Ideal.pow_le_pow_right m.le_succ this
  have hMdImpl : inverseUnivFilter H Λ g L = diagonal fun a => inverseUnivFilter H Λ g L a a := by
    ext a b
    by_cases hab : a = b
    · subst hab; simp
    · rw [diagonal_apply_ne _ hab, hoff a b hab]
  obtain ⟨M', -, hMM'⟩ := mulEqOne γ.toTwoFamGenSymData hM
  have hsh : inverseUnivFilter H Λ g L ∈ submoduleInProof_7 H O {0} := by rw [hMdImpl]; exact diagonalMemSubmodule_2 (Set.mem_singleton 0) _
  have hLogLePow_14 : inverseUnivFilter H Λ g L ∈ T H (⊤ : Subring O) := γ.tor (logBoundDiagonal γ.toTwoFamGenSymData hM) hMM' hsh fun _ => Subring.mem_top _
  refine ⟨k, inverseMemSubring _ hsL L, _, hLogLePow_14, fun i j => idealCondition_45 _ hL i j, ?_⟩
  rw [inverseUnivFilter, mul_assoc, hMulEqMulEqOneComm, mul_one]
end kaInProof_5

open PureShimura.L PureShimura.ChevalleyGroups.SumReverseKaTheory in
theorem topCastZero : IsOfFinAddOrderLinearIndependent := by
  intro n l H σ
  obtain ⟨c₀, hc₀⟩ := existsIsUnitFactorial_3 σ
  choose op hopImpl hValueEqZero_15 using σ.topInProof
  have hRingHomIdentity_3 : ∀ i, PureShimura.isKillingDistinct H.L ℤ i (op i) ≠ 0 := fun i h => hValueEqZero_15 i (by
    have : PureShimura.isKillingDistinct H.L ℝ i (op i) = ((PureShimura.isKillingDistinct H.L ℤ i (op i) : ℤ) : ℝ) := by simp [PureShimura.isKillingDistinct]
    rw [this, h, Int.cast_zero])
  obtain ⟨c1, hc1⟩ := Finite.exists_le fun i : Fin n => (PureShimura.isKillingDistinct H.L ℤ i (op i)).natAbs
  refine ⟨c₀ + c1 + 2, by omega, fun Λ O _ I _ _ ok => ?_⟩
  have hu : IsUnit (((c₀ + c1 + 2).factorial : ℕ) : O) := ok.unit'
  have γ : StdIsUnitSepKaData H O := hc₀ _ (by omega) O hu
  have hκ : ∀ i, H.wt i ≠ 0 → IsUnit (PureShimura.isKillingDistinct H.L O i (op i)) := fun i _ => by
    have : PureShimura.isKillingDistinct H.L O i (op i) = ((PureShimura.isKillingDistinct H.L ℤ i (op i) : ℤ) : O) := by simp [PureShimura.isKillingDistinct]
    rw [this]
    exact isUnitIdentity hu (hRingHomIdentity_3 i) ((hc1 i).trans (by omega))
  refine ⟨fun t₀ ht₀ hreg g hg hcg => subringEqMul_7 γ hopImpl hκ t₀ ht₀ hreg g hg hcg, fun y₀ y hy0 hu' hy => ?_⟩
  exact existsSubring_14 I (Ring.mul_inverse_cancel _ γ.two) y₀ y hy0 hu' hy

end PureShimura.ChevalleyGroups
