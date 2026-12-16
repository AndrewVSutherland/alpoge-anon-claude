import P.PadicFrobeniusMethod.WeightSupportedMatrices.ScalarColumnImage2
set_option autoImplicit false
noncomputable section
namespace PureShimura.ChevalleyGroups.Decompositions
open Matrix PureShimura.L
open SubgroupZModCondition (SingleSubmoduleSpanCoprimeData)
variable {n l : ℕ} {H : SingleSubmoduleSpanCoprimeData n l} {R : Type} [CommRing R] {Λ : LtImpl l} {A : Subring R} {Ψ toAffinePoint_50 : Set (Fin l → ℤ)}
variable {i j : Fin n} {m : ℤ} {ν μ : Fin l → ℤ} {g g' : FlipCondition n R}

variable (H Λ) in
def subringPadicAlgCl (ν : Fin l → ℤ) : Prop := ∀ i, H.wt i ≠ 0 → H.wt i ∈ Λ → H.wt i ⬝ᵥ ν ≠ 0
theorem subringPadicAlgCl.existsCharZeroIsAlgClosed (h : subringPadicAlgCl H Λ ν) : subringPadicAlgCl H Λ (-ν) := fun i a b => by rw [dotProduct_neg]; exact neg_ne_zero.2 (h i a b)
theorem valuePos_14 {v : Fin l → ℤ} (h : 0 ≤ v) (h0 : v ≠ 0) : 0 < v ⬝ᵥ 1 := by
  obtain ⟨k, hk⟩ := Function.ne_iff.1 h0
  exact Finset.sum_pos' (fun k _ => by simpa using h k) ⟨k, Finset.mem_univ _, by simpa using lt_of_le_of_ne (h k) (Ne.symm hk)⟩
theorem baseElim (σ : Std H) : subringPadicAlgCl H Λ 1 := fun i a _ => (σ.base.2 i).elim (fun h => (valuePos_14 h a).ne') fun h e => by
  have := valuePos_14 (neg_nonneg.2 h) (neg_ne_zero.2 a)
  rw [neg_dotProduct, e] at this; omega
variable (H Λ) in
structure InrInlCondition_2 (i : Fin n) (ν measureInProof_22 ν' : Fin l → ℤ) : Prop where
  mem : H.wt i ∈ Λ
  pos : 0 < H.wt i ⬝ᵥ ν
  zero : H.wt i ⬝ᵥ measureInProof_22 = 0
  neg : H.wt i ⬝ᵥ ν' < 0
  hValuePos_12 : ∀ a, a ≠ i → H.wt a ∈ Λ → 0 < H.wt a ⬝ᵥ ν → 0 < H.wt a ⬝ᵥ measureInProof_22 ∧ 0 < H.wt a ⬝ᵥ ν'
theorem polynomialIdentity_2 (σ : Std H) (hν : subringPadicAlgCl H Λ ν) (h : ∃ i, H.wt i ∈ Λ ∧ 0 < H.wt i ⬝ᵥ ν ∧ H.wt i ⬝ᵥ μ < 0) :
    ∃ i measureInProof_22 ν', H.wt i ⬝ᵥ μ < 0 ∧ InrInlCondition_2 H Λ i ν measureInProof_22 ν' := by
  obtain ⟨i, hi, aevalEqZero⟩ := Set.exists_min_image {i | H.wt i ∈ Λ ∧ 0 < H.wt i ⬝ᵥ ν ∧ H.wt i ⬝ᵥ μ < 0} (fun i => H.wt i ⬝ᵥ ν) (Set.toFinite _) h
  obtain ⟨h1, h2, h3⟩ := hi
  obtain ⟨j, e⟩ := topInProof σ i
  obtain ⟨_, ρ, c⟩ := σ.arithmeticActionIdentity_3 (valueNeZero_39 h2.ne') e
  refine ⟨i, (2 : ℤ) • ν - (H.wt i ⬝ᵥ ν) • ρ, (4 : ℤ) • ν - (2 * (H.wt i ⬝ᵥ ν) + 1) • ρ, h3, h1, h2, ?_, ?_, fun a a1 a2 a3 => ?_⟩ <;>
    simp only [dotProduct_sub, dotProduct_smul, smul_eq_mul]
  · rw [c.two]; omega
  · rw [c.two]; omega
  have b2Impl := (c.valuationLePow a).2
  by_cases k : 0 < H.wt a ⬝ᵥ ρ
  · obtain ⟨b, hb⟩ := transitionMapImpl c k
    have e1 := H.grImpl _ _ _ hb
    have b0Impl : H.wt b ≠ 0 := fun z => a1 (H.one _ _ (by rw [e1, z, add_zero]) (valueNeZero_39 a3.ne'))
    have b1Impl : H.wt b ∈ Λ := by simpa [e1] using sub_mem a2 h1
    obtain ⟨b', e'⟩ := topInProof σ b
    have e2 : ∀ s, H.wt a ⬝ᵥ s = H.wt i ⬝ᵥ s + H.wt b ⬝ᵥ s := fun s => by rw [e1, add_dotProduct]
    have q1Impl := hν b b0Impl b1Impl
    have q2Impl := e2 ν
    have q3Impl := e2 μ
    have q4Impl := eqNegOfAddEqZeroRightNegDotProductEq e' ν
    have q5 := eqNegOfAddEqZeroRightNegDotProductEq e' μ
    have q6 : 0 < H.wt b ⬝ᵥ ν := by
      by_contra f
      by_cases f' : H.wt a ⬝ᵥ μ < 0
      · have : H.wt i ⬝ᵥ ν ≤ H.wt a ⬝ᵥ ν := aevalEqZero a ⟨a2, a3, f'⟩
        omega
      · have : H.wt i ⬝ᵥ ν ≤ H.wt b' ⬝ᵥ ν := aevalEqZero b' ⟨topMemRangeBound_2 e' b1Impl, by omega, by omega⟩
        omega
    have := mul_nonneg h2.le (sub_nonneg.2 b2Impl)
    constructor <;> nlinarith
  · have := mul_nonneg h2.le (neg_nonneg.2 (not_lt.1 k))
    constructor <;> nlinarith
theorem InrInlCondition_2.aDistinct {measureInProof_22 ν'} (d : InrInlCondition_2 H Λ i ν measureInProof_22 ν') (σ : Std H) (hν : subringPadicAlgCl H Λ ν) {a} (h : H.wt a ∈ Λ) (p : 0 < H.wt a ⬝ᵥ measureInProof_22) :
    a ≠ i ∧ 0 < H.wt a ⬝ᵥ ν := by
  obtain ⟨b, e⟩ := topInProof σ a
  have q0 := hν a (valueNeZero_39 p.ne') h
  have q1Impl := eqNegOfAddEqZeroRightNegDotProductEq e measureInProof_22
  have q2Impl := d.hValuePos_12 b (fun f => by rw [f, d.zero] at q1Impl; omega) (topMemRangeBound_2 e h)
  rw [eqNegOfAddEqZeroRightNegDotProductEq e, q1Impl] at q2Impl
  exact ⟨fun f => by rw [f, d.zero] at p; omega, by omega⟩
theorem ncardLtSuccSelf (σ : Std H) (hμ : subringPadicAlgCl H Λ μ) {P : (Fin l → ℤ) → Prop}
    (st : ∀ i ν measureInProof_22 ν', subringPadicAlgCl H Λ ν → subringPadicAlgCl H Λ ν' → H.wt i ⬝ᵥ μ < 0 → InrInlCondition_2 H Λ i ν measureInProof_22 ν' → P ν' → P ν)
    (b : ∀ ν, (∀ i, H.wt i ∈ Λ → 0 < H.wt i ⬝ᵥ ν → 0 < H.wt i ⬝ᵥ μ) → P ν) (hν : subringPadicAlgCl H Λ ν) : P ν := by
  obtain ⟨N, hN⟩ : ∃ N, {i | H.wt i ∈ Λ ∧ 0 < H.wt i ⬝ᵥ ν ∧ H.wt i ⬝ᵥ μ < 0}.ncard < N := ⟨_, Nat.lt_succ_self _⟩
  induction N generalizing ν with
  | zero => omega
  | succ N ih =>
    by_cases h : ∃ i, H.wt i ∈ Λ ∧ 0 < H.wt i ⬝ᵥ ν ∧ H.wt i ⬝ᵥ μ < 0
    · obtain ⟨i, measureInProof_22, ν', h3, d⟩ := polynomialIdentity_2 σ hν h
      have k1Impl : ∀ a, H.wt a ∈ Λ → 0 < H.wt a ⬝ᵥ ν → H.wt a ⬝ᵥ ν' ≠ 0 ∧ (H.wt a ⬝ᵥ ν' < 0 → H.wt a ⬝ᵥ μ < 0) := fun a b c => by
        by_cases f : a = i
        · rw [f]; exact ⟨d.neg.ne, fun _ => h3⟩
        · have := d.hValuePos_12 a f b c; omega
      have k2Impl : ∀ a, H.wt a ≠ 0 → H.wt a ∈ Λ → H.wt a ⬝ᵥ ν' ≠ 0 ∧ (0 < H.wt a ⬝ᵥ ν' → H.wt a ⬝ᵥ μ < 0 → 0 < H.wt a ⬝ᵥ ν) := fun a b c => by
        obtain ⟨a', e'⟩ := topInProof σ a
        have q0 := hν a b c
        have q1Impl := k1Impl a c
        have q2Impl := k1Impl a' (topMemRangeBound_2 e' c)
        rw [eqNegOfAddEqZeroRightNegDotProductEq e', eqNegOfAddEqZeroRightNegDotProductEq e', eqNegOfAddEqZeroRightNegDotProductEq e'] at q2Impl
        omega
      have r : subringPadicAlgCl H Λ ν' := fun a b c => (k2Impl a b c).1
      refine st i ν measureInProof_22 ν' hν r h3 d (ih r (lt_of_lt_of_le (Set.ncard_lt_ncard ?_ (Set.toFinite _)) (Nat.le_of_lt_succ hN)))
      exact ⟨fun a c => ⟨c.1, (k2Impl a (valueNeZero_39 c.2.1.ne') c.1).2 c.2.1 c.2.2, c.2.2⟩, fun c => d.neg.not_gt (c ⟨d.mem, d.pos, h3⟩).2.1⟩
    · exact b ν fun i a c => lt_of_le_of_ne (not_lt.1 fun e => h ⟨i, a, c, e⟩) (hμ i (valueNeZero_39 c.ne') a).symm
theorem addMemMvPolynomialMem (Λ : LtImpl l) : ∀ v ∈ (Λ : Set (Fin l → ℤ)), ∀ w ∈ (Λ : Set (Fin l → ℤ)), v + w ∈ (Λ : Set (Fin l → ℤ)) := fun _ a _ b => add_mem a b
theorem mvPolynomialIffSubmodule (γ : TwoFamGenSymData H R) : g ∈ mvPolynomialInProof_6 H Λ ⊤ ν ↔ MvPolynomialIsHomogeneousCondition H.L g ∧ g - 1 ∈ submoduleInProof_7 H R (mvPolynomialInProof_3 Λ ν 0) :=
  ⟨fun h => (γ.aevalIdentityInl_6 (addMemMvPolynomialMem Λ)).ge h, fun h => (γ.aevalIdentityInl_6 (addMemMvPolynomialMem Λ)).le h⟩
theorem lamMemPow {S : Submonoid (FlipCondition n R)} {s : List (Fin n)} {a : MatrixMvPolynomialCondition n R} (h : ∀ i ∈ s, x H i (a i) ∈ S) : F H s a ∈ S :=
  list_prod_mem fun _ b => by obtain ⟨i, c, rfl⟩ := List.mem_map.1 b; exact h i c
theorem split (γ : TwoFamGenSymData H R) (h1 : H.wt i ∈ Λ) (h2 : 0 < H.wt i ⬝ᵥ ν) (hg : g ∈ mvPolynomialInProof_6 H Λ ⊤ ν) :
    ∃ u ∈ U H ⊤ {v | v ∈ Λ ∧ 0 < v ⬝ᵥ ν ∧ v ≠ H.wt i}, ∃ a, g = u * x H i a := by
  classical
  obtain ⟨s, nd, hs⟩ : ∃ s : List (Fin n), s.Nodup ∧ ∀ a, a ∈ s ↔ a ≠ i ∧ H.wt a ∈ mvPolynomialInProof_3 Λ ν 0 :=
    ⟨((Finset.univ.filter fun a => H.wt a ∈ mvPolynomialInProof_3 Λ ν 0).erase i).toList, Finset.nodup_toList _, by simp⟩
  obtain ⟨a, ⟨-, rfl⟩, -⟩ := γ.centerInvariant (addMemMvPolynomialMem Λ) (s := s.concat i) (List.Nodup.concat (fun b => ((hs i).1 b).1 rfl) nd) (fun a => by
    rw [List.concat_eq_append, List.mem_append, List.mem_singleton, hs]
    by_cases f : a = i
    · exact iff_of_true (Or.inr f) (f ▸ ⟨h1, h2⟩)
    · simp [f]) ((mvPolynomialIffSubmodule γ).1 hg)
  refine ⟨F H s a, lamMemPow fun b c => ?_, a i, by simp [F]⟩
  obtain ⟨c1, c2⟩ := (hs b).1 c
  exact submonoidSubsetClosureMem_2 (vNeZero c2) ⟨c2.1, c2.2, fun f => c1 (H.one _ _ f (vNeZero c2))⟩ trivial
section
variable (γ : TwoFamGenSymData H R) (σ : Std H) {Z : Set (FlipCondition n R)}
  (hZImpl : ∀ i j, H.wt i ≠ 0 → H.wt i ∈ Λ → H.wt i + H.wt j = 0 → ∀ a, ∀ z ∈ Z, ∃ b, ∃ z' ∈ Z, x H i a * z = x H j b * z') (hμ : subringPadicAlgCl H Λ μ)
include γ σ hZImpl hμ
theorem divNatInProof (hν : subringPadicAlgCl H Λ ν) (hg : g ∈ mvPolynomialInProof_6 H Λ ⊤ ν) {z} (hz : z ∈ Z) : ∃ u ∈ mvPolynomialInProof_6 H Λ ⊤ μ, ∃ z' ∈ Z, g * z = u * z' := by
  refine ncardLtSuccSelf σ hμ (P := fun ν => ∀ g ∈ mvPolynomialInProof_6 H Λ ⊤ ν, ∀ z ∈ Z, ∃ u ∈ mvPolynomialInProof_6 H Λ ⊤ μ, ∃ z' ∈ Z, g * z = u * z')
    (fun i ν measureInProof_22 ν' _ _ _ d ih g hg z hz => ?_) (fun ν h g hg z hz => ⟨g, gMemMvPolynomial_3 hg fun i _ b => ⟨b.1, h i b.1 b.2⟩, z, hz, rfl⟩) hν g hg z hz
  obtain ⟨j, e⟩ := topInProof σ i
  obtain ⟨v, hvImpl, a, rfl⟩ := split γ d.mem d.pos hg
  obtain ⟨b, z', hz', e1⟩ := hZImpl i j (valueNeZero_39 d.pos.ne') d.mem e a z hz
  rw [mul_assoc, e1, ← mul_assoc]
  exact ih _ (mul_mem (gMemMvPolynomial_3 hvImpl fun a _ c => ⟨c.1, (d.hValuePos_12 a (fun f => c.2.2 (by rw [f])) c.1 c.2.1).2⟩)
    (mvPolynomialMembership_7 (topMemRangeBound_2 e d.mem) (by have := d.neg; rw [eqNegOfAddEqZeroRightNegDotProductEq e]; omega) trivial)) z' hz'
theorem valuationIdentity_6 (h1 : 1 ∈ Z) (hT : ∀ u, ∀ z ∈ Z, logBound_4 H u * z ∈ Z) (hg : g ∈ G H Λ ⊤) : ∃ u ∈ mvPolynomialInProof_6 H Λ ⊤ μ, ∃ z ∈ Z, g = u * z := by
  have := submonoidOneIdentity (P := fun g => ∀ u ∈ mvPolynomialInProof_6 H Λ ⊤ μ, ∀ z ∈ Z, ∃ u' ∈ mvPolynomialInProof_6 H Λ ⊤ μ, ∃ z' ∈ Z, g * (u * z) = u' * z')
    (fun t _ u a z b => ?_) (fun i a b c _ u d z f => ?_) (fun a b pa pb u d z f => ?_) hg 1 (one_mem _) 1 h1
  · simpa using this
  · obtain ⟨y, y1Impl, y2⟩ := mulIdentity_81 (logBoundMemSubring t) a
    exact ⟨y, y1Impl, _, hT t z b, by rw [← mul_assoc, y2, mul_assoc]⟩
  · by_cases k : 0 < H.wt i ⬝ᵥ μ
    · exact ⟨_, mul_mem (mvPolynomialMembership_7 b k trivial) d, z, f, (mul_assoc _ _ _).symm⟩
    obtain ⟨u1, p1, z1Impl, p2, p3Impl⟩ := divNatInProof γ σ hZImpl hμ.existsCharZeroIsAlgClosed hμ d f
    rw [p3Impl, ← mul_assoc]
    exact divNatInProof γ σ hZImpl hμ hμ.existsCharZeroIsAlgClosed (mul_mem (mvPolynomialMembership_7 b (by have := hμ i a b; rw [dotProduct_neg]; omega) trivial) p1) p2
  · obtain ⟨u1, p1, z1Impl, p2, p3Impl⟩ := pb u d z f
    rw [mul_assoc, p3Impl]
    exact pa u1 p1 z1Impl p2
end

abbrev diagonalFMembershipDiagonal (l : ℕ) := (Fin l → ℤ) ≃+ (Fin l → ℤ)
variable (H) in
def ProjectiveVarietiesCondition (w : diagonalFMembershipDiagonal l) (g : FlipCondition n R) : Prop := ∀ a b, H.wt a ≠ w (H.wt b) → g a b = 0
variable (H R) in
def diagonalFMembership (v : Fin l → ℤ) : FlipCondition n R := diagonal fun a => if H.wt a = v then 1 else 0
variable {w w' : diagonalFMembershipDiagonal l}
theorem ProjectiveVarietiesCondition.inlGtInr (h : ProjectiveVarietiesCondition H w g) (v) : diagonalFMembership H R (w v) * g = g * diagonalFMembership H R v := Matrix.ext fun a b => by
  rw [diagonalFMembership, diagonalFMembership, diagonal_mul, mul_diagonal]
  by_cases f : H.wt a = w (H.wt b)
  · simp [f]
  · simp [h a b f]
theorem ProjectiveVarietiesCondition.fderivIdentity (h : ProjectiveVarietiesCondition H w g) (e : g * g' = 1) : ProjectiveVarietiesCondition H w.symm g' := fun a b f => by
  have : g' * diagonalFMembership H R (w (H.wt a)) = diagonalFMembership H R (H.wt a) * g' := by
    rw [← mul_one (g' * _), ← e, mul_assoc, ← mul_assoc _ g, h.inlGtInr, ← mul_assoc, ← mul_assoc, mul_eq_one_comm.1 e, one_mul]
  have := congrFun (congrFun this a) b
  rw [diagonalFMembership, diagonalFMembership, diagonal_mul, mul_diagonal, if_pos rfl, one_mul, if_neg fun z => f (by rw [z, w.symm_apply_apply]), mul_zero] at this
  exact this.symm
theorem ProjectiveVarietiesCondition.mul (h : ProjectiveVarietiesCondition H w g) (h' : ProjectiveVarietiesCondition H w' g') : ProjectiveVarietiesCondition H (w'.trans w) (g * g') := fun a b f =>
  Matrix.mul_apply.trans (Finset.sum_eq_zero fun s _ => by
    by_cases k : H.wt s = w' (H.wt b)
    · rw [h a s (by rwa [k]), zero_mul]
    · rw [h' s b k, mul_zero])
theorem reflInProof_5 (h : g ∈ submoduleInProof_7 H R {0}) : ProjectiveVarietiesCondition H (.refl _) g := fun a b f => h a b (sub_ne_zero.2 f)
theorem reflInProof (h : g ∈ T H A) : ProjectiveVarietiesCondition H (.refl _) g := by
  obtain ⟨u, -, rfl⟩ := coeffIff.1 h
  exact reflInProof_5 (diagonalMemSubmodule_2 (Set.mem_singleton _) _)
theorem ProjectiveVarietiesCondition.mvPolynomialPolynomial_2 (h : ProjectiveVarietiesCondition H w g) (h' : ProjectiveVarietiesCondition H w.symm g') : g' * g ∈ submoduleInProof_7 H R {0} := fun a b f =>
  h'.mul h a b fun z => f (by simpa [sub_eq_zero] using z)
theorem existsNeZeroInjective (h : g = g') (a b) : g a b = g' a b := by rw [h]
theorem valueNeZero_27 [Nontrivial R] (e : g * g' = 1) (j) : ∃ i, g i j ≠ 0 := by
  by_contra! f
  simpa [Matrix.mul_apply, f] using existsNeZeroInjective (mul_eq_one_comm.1 e) j j
theorem ProjectiveVarietiesCondition.scalarColumnImage (h : ProjectiveVarietiesCondition H w g) (hj : H.wt j ≠ 0) (e : H.wt i = w (H.wt j)) (a) (f : a ≠ i) : g a j = 0 :=
  h a j fun z => f (H.one _ _ (z.trans e.symm) (z ▸ (map_ne_zero_iff w w.injective).2 hj))
theorem ProjectiveVarietiesCondition.conj (h : ProjectiveVarietiesCondition H w g) (hm : MvPolynomialIsHomogeneousCondition H.L g) (hj : H.wt j ≠ 0) (e : H.wt i = w (H.wt j)) (a : R) :
    g * x H j a = x H i (g i j * a) * g := mulIdentity_286 (by rw [hm, Decompositions.scalarColumnImage (h.scalarColumnImage hj e), matrixMapSmulEq, smul_mul_assoc]) a
theorem ProjectiveVarietiesCondition.ex [Nontrivial R] (h : ProjectiveVarietiesCondition H w g) (γ : TwoFamGenSymData H R) (hg : g ∈ G H Λ A) (j) : ∃ i, H.wt i = w (H.wt j) ∧ H.wt i - H.wt j ∈ Λ := by
  obtain ⟨g', -, e⟩ := mulEqOne γ hg
  obtain ⟨i, hi⟩ := valueNeZero_27 e j
  exact ⟨i, by_contra fun f => hi (h i j f), by_contra fun f => hi (gMemSubmodule hg i j f)⟩
def ratFuncEqTop (v ν : Fin l → ℤ) (h : v ⬝ᵥ ν = 2) : diagonalFMembershipDiagonal l := AddEquiv.mk' (Function.Involutive.toPerm (fun s => s - (s ⬝ᵥ ν) • v) fun s => by
    simp only [sub_dotProduct, smul_dotProduct, h, smul_eq_mul]; module) fun s t => by
  show s + t - ((s + t) ⬝ᵥ ν) • v = s - (s ⬝ᵥ ν) • v + (t - (t ⬝ᵥ ν) • v)
  rw [add_dotProduct]; module
theorem subIdentity_111 {v : Fin l → ℤ} (h : v ⬝ᵥ ν = 2) (s) : ratFuncEqTop v ν h s = s - (s ⬝ᵥ ν) • v := rfl
theorem singleEqDiagonal (c : EvalDistinctExpSymCondition H i j m ν) (two : IsUnit (2 : R)) {p : R} (hp : 2 * p = m) :
    ad H.L R (ad H.L R (Pi.single i 1) *ᵥ Pi.single j 1) = diagonal fun a => ((H.wt a ⬝ᵥ ν : ℤ) : R) * p := by
  rw [mulIdentity_3, derivativeEqCoeff, derivativeEqCoeff]
  ext s t
  have := congrArg (Int.cast : ℤ → R) (congrFun (congrFun c.colIdentity s) t)
  rw [Matrix.smul_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply, smul_eq_mul, smul_eq_mul,
    diagonal_apply] at this
  refine two.mul_left_cancel ?_
  rw [Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply, diagonal_apply]
  simp only [map_apply]
  push_cast at this
  rw [this, ← hp]
  split_ifs <;> ring
theorem small (γ : TwoFamGenSymData H R) {k : ℤ} (h0 : k ≠ 0) (h1 : -4 ≤ k) (h2 : k ≤ 4) : IsUnit (k : R) := by
  have : IsUnit ((12 : ℤ) : R) := by
    convert (γ.two.mul γ.two).mul γ.three using 1; norm_num
  refine isUnit_of_dvd_unit (Int.cast_dvd_cast _ _ ?_) this
  interval_cases k <;> first | exact (h0 rfl).elim | norm_num
theorem twoInProof_4 (γ : TwoFamGenSymData H R) (c : EvalDistinctExpSymCondition H i j m ν) {p a b : R} (hp : 2 * p = m) (e : p * a * b = -1) :
    ProjectiveVarietiesCondition H (ratFuncEqTop _ ν c.two) (x H i a * x H j b * x H i a) := by
  have hi : H.wt i ≠ 0 := valueNeZero_39 (by rw [c.two]; omega)
  have hj := valueNeZero_30 c.topInProof hi
  have j2Impl := eqNegOfAddEqZeroRightNegDotProductEq c.topInProof ν
  have m1 := AddSubgroup.mem_zmultiples (H.wt i)
  have hg : x H i a * x H j b * x H i a ∈ G H (.zmultiples (H.wt i)) ⊤ :=
    mul_mem (mul_mem (leSupRightMvPolynomialMem hi m1 trivial) (leSupRightMvPolynomialMem hj (topMemRangeBound_2 c.topInProof m1) trivial)) (leSupRightMvPolynomialMem hi m1 trivial)
  have D := singleEqDiagonal c γ.two hp
  have hh := Ring.mul_inverse_cancel _ γ.two
  have q : ∀ s, ad H.L R (Pi.single s 1) *ᵥ ad H.L R (Pi.single i 1) *ᵥ Pi.single j 1 = -((((H.wt s ⬝ᵥ ν : ℤ) : R) * p) • (Pi.single s 1 : MatrixMvPolynomialCondition n R)) := fun s => by
    rw [mulVecDotProductEq, D, diagonalEqSingle]
  have q1Impl := q i
  have q2Impl := q j
  have q3Impl := mulVecDotProductEq (L := H.L) (R := R) (Pi.single j 1) (Pi.single i 1)
  rw [j2Impl] at q2Impl
  rw [c.two] at q1Impl q2Impl
  obtain ⟨h, submoduleGt_4⟩ : ∃ h, ad H.L R (Pi.single i 1) *ᵥ Pi.single j 1 = h := ⟨_, rfl⟩
  rw [submoduleGt_4] at q1Impl q2Impl q3Impl D
  have nodeInProof : ∀ s (a : R) v, x H s a *ᵥ v = v + a • ad H.L R (Pi.single s 1) *ᵥ v + (Ring.inverse 2 * a ^ 2) • ad H.L R (Pi.single s 1) *ᵥ ad H.L R (Pi.single s 1) *ᵥ v := fun s a v => by
    rw [x, add_mulVec, add_mulVec, one_mulVec, smul_mulVec, smul_mulVec, pow_two (ad H.L R (Pi.single s 1)), mulVec_mulVec]
  have tendstoGtAtTop : x H i a *ᵥ Pi.single i 1 = Pi.single i 1 := by rw [nodeInProof, singleEqZero]; simp
  have r1 : x H i a *ᵥ h = h - (2 * p * a) • (Pi.single i 1 : MatrixMvPolynomialCondition n R) := by
    rw [nodeInProof, q1Impl, mulVec_neg, mulVec_smul, singleEqZero]; push_cast; module
  have r2 : x H j b *ᵥ h = h + (2 * p * b) • (Pi.single j 1 : MatrixMvPolynomialCondition n R) := by
    rw [nodeInProof, q2Impl, mulVec_neg, mulVec_smul, singleEqZero]; push_cast; module
  have addBound : x H j b *ᵥ (h - (2 * p * a) • (Pi.single i 1 : MatrixMvPolynomialCondition n R)) = -h - (2 * p * a) • (Pi.single i 1 : MatrixMvPolynomialCondition n R) := by
    rw [mulVec_sub, mulVec_smul, r2, nodeInProof, q3Impl, mulVec_neg, q2Impl]
    push_cast
    match_scalars <;> first | ring1 | linear_combination 2 * e | linear_combination (2 * p * b) * e + (2 * p ^ 2 * a * b ^ 2) * hh
  have zMod_4 := logBoundDiagonal γ hg h
  rw [← mulVec_mulVec, ← mulVec_mulVec, r1, addBound, mulVec_sub, mulVec_neg, r1, mulVec_smul, tendstoGtAtTop, neg_sub, sub_sub_cancel_left, matrixMapNegEq, D] at zMod_4
  intro s t f
  by_contra z
  obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.1 (by_contra fun y => z (gMemSubmodule hg s t y) : H.wt s - H.wt t ∈ AddSubgroup.zmultiples (H.wt i))
  have k1Impl := congrArg (· ⬝ᵥ ν) hk
  simp only [smul_dotProduct, sub_dotProduct, c.two, smul_eq_mul] at k1Impl
  have b1Impl := c.valuationLePow s
  have b2Impl := c.valuationLePow t
  have hboundaryEq := congrFun (congrFun zMod_4 s) t
  rw [neg_mul, Matrix.neg_apply, mul_diagonal, diagonal_mul] at hboundaryEq
  refine z (((small γ (k := H.wt s ⬝ᵥ ν + H.wt t ⬝ᵥ ν) (fun y => f ?_) (by omega) (by omega)).mul
    (IsUnit.of_mul_eq_one (a := p) (-(a * b)) (by linear_combination -e))).mul_right_eq_zero.1 ?_)
  · rw [subIdentity_111, show H.wt t ⬝ᵥ ν = -k by omega, neg_smul, hk]; abel
  · push_cast; linear_combination hboundaryEq

end PureShimura.ChevalleyGroups.Decompositions
