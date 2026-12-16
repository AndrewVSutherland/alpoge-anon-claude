import P.PadicFrobeniusMethod.WeightSupportedMatrices.StdSubmonoid
set_option autoImplicit false
noncomputable section
namespace PureShimura.ChevalleyGroups
open Matrix PureShimura.L
open SubgroupZModCondition (SingleSubmoduleSpanCoprimeData)
variable {n l : ℕ} {H : SingleSubmoduleSpanCoprimeData n l} {R : Type} [CommRing R]
variable {ν ρ : Fin l → ℤ} {Λ : LtImpl l} {S S' S'' : Set (Fin l → ℤ)} {g g' u : FlipCondition n R} {y h d : MatrixMvPolynomialCondition n R} {k : ℕ}

variable (H R) in
def submoduleInProof_108 (S : Set (Fin l → ℤ)) : Submodule R (MatrixMvPolynomialCondition n R) where
  carrier := {y | ∀ i, H.wt i ∉ S → y i = 0}
  add_mem' := fun a b i h => by rw [Pi.add_apply, a i h, b i h, add_zero]
  zero_mem' := fun _ _ => rfl
  smul_mem' := fun c _ a i h => by rw [Pi.smul_apply, a i h, smul_zero]
variable (H R) in
def intermediateFieldAlgebraicClosure (S : Set (Fin l → ℤ)) : Submonoid (FlipCondition n R) where
  carrier := {g | ∀ y ∈ submoduleInProof_108 H R S, g *ᵥ y ∈ submoduleInProof_108 H R S}
  one_mem' := fun y a => by rwa [one_mulVec]
  mul_mem' := fun a b y c => by rw [← mulVec_mulVec]; exact a _ (b y c)
theorem singleMemSubmodule_3 {b} (e : H.wt b ∈ S) : Pi.single b (1 : R) ∈ submoduleInProof_108 H R S := fun _ f => Pi.single_eq_of_ne (fun g => f (by rwa [g])) _
theorem submoduleMembership_103 (e : ∀ a b, H.wt a ∉ S' → H.wt b ∈ S → g a b = 0) (hy : y ∈ submoduleInProof_108 H R S) : g *ᵥ y ∈ submoduleInProof_108 H R S' := fun a f =>
  show ∑ b, g a b * y b = 0 from Finset.sum_eq_zero fun b _ => (em _).elim (fun c => mul_eq_zero_of_left (e a b f c) _) fun c => mul_eq_zero_of_right _ (hy b c)
theorem mulIff_4 : g ∈ intermediateFieldAlgebraicClosure H R S ↔ ∀ a b, H.wt a ∉ S → H.wt b ∈ S → g a b = 0 :=
  ⟨fun e a b c f => by simpa using e _ (singleMemSubmodule_3 f) a c, fun e _ => submoduleMembership_103 e⟩
theorem submoduleMembership_10 (hg : g ∈ submoduleInProof_7 H R S) (hy : y ∈ submoduleInProof_108 H R S') (e : ∀ v ∈ S, ∀ w ∈ S', v + w ∈ S'') : g *ᵥ y ∈ submoduleInProof_108 H R S'' :=
  submoduleMembership_103 (fun a b c f => hg a b fun t => c (sub_add_cancel (H.wt a) _ ▸ e _ t _ f)) hy
theorem vMemSubmodule_4 (S) (y : MatrixMvPolynomialCondition n R) : ∃ v ∈ submoduleInProof_108 H R S, v - y ∈ submoduleInProof_108 H R Sᶜ ∧ ∀ S', y ∈ submoduleInProof_108 H R S' → v ∈ submoduleInProof_108 H R S' := by
  classical
  exact ⟨fun i => if H.wt i ∈ S then y i else 0, fun i a => if_neg a, fun i a => by simp [not_not.1 a], fun S' a i b => by simp [a i b]⟩
theorem valueEqZero_264 (a : y ∈ submoduleInProof_108 H R S) (b : y ∈ submoduleInProof_108 H R Sᶜ) : y = 0 := funext fun i => (em _).elim (fun c => b i (not_not.2 c)) (a i)
def Bp (ν : Fin l → ℤ) : Set (Fin l → ℤ) := {v | 0 < v ⬝ᵥ ν}
def addSubgroupLam (ν : Fin l → ℤ) : AddSubmonoid (Fin l → ℤ) where
  carrier := {v | 0 ≤ v ⬝ᵥ ν}
  zero_mem' := (zero_dotProduct ν).ge
  add_mem' := fun {a b} c e => (add_nonneg c e).trans_eq (add_dotProduct a b ν).symm
theorem gMembership_3 (hg : g ∈ submoduleInProof_7 H R (addSubgroupLam ν)) : g ∈ intermediateFieldAlgebraicClosure H R (Bp ν) ∧ g ∈ intermediateFieldAlgebraicClosure H R (Bp (-ν))ᶜ :=
  ⟨fun _ a => submoduleMembership_10 hg a fun v b w c => (add_pos_of_nonneg_of_pos b c).trans_eq (add_dotProduct v w ν).symm,
    fun _ a => submoduleMembership_10 hg a fun v b w c => by
      have : 0 ≤ v ⬝ᵥ ν := b
      simp only [Bp, Set.mem_compl_iff, Set.mem_setOf_eq, dotProduct_neg, add_dotProduct] at c ⊢; omega⟩
theorem TwoFamGenSymData.uMemSubmodule (γ : TwoFamGenSymData H R) {A : Subring R} (hu : u ∈ mvPolynomialInProof_6 H Λ A ν) : u ∈ submoduleInProof_7 H R (addSubgroupLam ν) := (γ.submoduleBound_7 (fun _ _ a => a.2.le) hu).2

theorem submatrixEqMul (hy : y ∈ submoduleInProof_108 H R S) {a} (e : -H.wt a ∉ S) : (isKillingDistinct H.L R *ᵥ y) a = 0 := by
  rw [← single_one_dotProduct a (_ *ᵥ _), traceIdentity]
  exact Finset.sum_eq_zero fun b _ => mulMemSubmodule (S'' := {0}ᶜ) (singleMemSubmodule_2 (S := {H.wt a}) rfl) (submoduleMembership_7 hy)
    (by rintro _ rfl w c f; exact e (eq_neg_of_add_eq_zero_right f ▸ c)) b b (by simp)
theorem TwoFamGenSymData.matrixInProof_78 (γ : TwoFamGenSymData H R) (hm : MvPolynomialIsHomogeneousCondition H.L g) (e : g * g' = 1) (s : ∀ w, w ∈ S' ↔ -w ∉ S) (k : g' ∈ intermediateFieldAlgebraicClosure H R S') : g ∈ intermediateFieldAlgebraicClosure H R S := fun y hy => by
  obtain ⟨v, v1, v2, -⟩ := vMemSubmodule_4 (H := H) S (g *ᵥ y)
  rwa [← sub_eq_zero.1 (mulVec_injective_of_isUnit ((isUnit_iff_isUnit_det _).2 γ.isKillingDistinct) (a₂ := 0) (funext fun a => ?_) : v - g *ᵥ y = 0)]
  rw [mulVec_zero, Pi.zero_apply]
  by_cases f : -H.wt a ∈ S
  · exact submatrixEqMul v2 (not_not.2 f)
  rw [mulVec_sub, Pi.sub_apply, submatrixEqMul v1 f, zero_sub, neg_eq_zero, ← single_one_dotProduct a (_ *ᵥ _), ← one_mulVec (Pi.single a (1 : R)), ← e,
    ← mulVec_mulVec, ← vecMul_transpose g, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, hm.isKillingDistinct e]
  exact Finset.sum_eq_zero fun b _ => (em _).elim (fun c => mul_eq_zero_of_right _ (submatrixEqMul hy ((s _).1 c)))
    fun c => mul_eq_zero_of_left (k _ (singleMemSubmodule_3 ((s _).2 f)) b c) _

theorem TwoFamGenSymData.subMemSubmodule_4 (γ : TwoFamGenSymData H R) (hy : y ∈ submoduleInProof_108 H R (mvPolynomialInProof_3 Λ ν k)) : ∃ u ∈ mvPolynomialInProof_6 H Λ ⊤ ν, u - 1 - ad H.L R y ∈ submoduleInProof_7 H R (mvPolynomialInProof_3 Λ ν (k + 1)) := by
  classical
  have hS : ∀ v ∈ (Λ : Set (Fin l → ℤ)), ∀ w ∈ (Λ : Set (Fin l → ℤ)), v + w ∈ (Λ : Set (Fin l → ℤ)) := fun _ a _ b => add_mem a b
  let s := Finset.univ.filter fun i => H.wt i ∈ mvPolynomialInProof_3 Λ ν 0
  have h1 : ∀ i ∈ s.toList, H.wt i ∈ mvPolynomialInProof_3 Λ ν 0 := by simp [s]
  have := (γ.addMemSubmodule hS h1 0 hy).2
  rw [zero_add, show F H s.toList (0 : MatrixMvPolynomialCondition n R) = 1 by simp [F, oneIdentity_9], ← List.sum_toFinset _ s.nodup_toList,
    Finset.sum_subset (Finset.subset_univ _) fun i _ c => by
      rw [hy i fun a => c (by simpa [s] using ⟨a.1, (Int.natCast_nonneg k).trans_lt a.2⟩), zero_smul], ← singleIdentity_3] at this
  exact ⟨_, γ.lamIff.2 (γ.submonoidEqOne hS h1 y).1, this⟩
theorem TwoFamGenSymData.valuationIdentity_10 (γ : TwoFamGenSymData H R) (hd : ad H.L R h = diagonal d) (h0 : h ∈ submoduleInProof_108 H R {0}) (hu : ∀ a, H.wt a ∈ mvPolynomialInProof_3 Λ ν 0 → IsUnit (d a))
    (hy : y - h ∈ submoduleInProof_108 H R (mvPolynomialInProof_3 Λ ν 0)) : ∃ u ∈ mvPolynomialInProof_6 H Λ ⊤ ν, u *ᵥ y = h := by
  have : ∀ k, ∃ u ∈ mvPolynomialInProof_6 H Λ ⊤ ν, u *ᵥ y - h ∈ submoduleInProof_108 H R (mvPolynomialInProof_3 Λ ν k) := fun k => by
    induction k with
    | zero => exact ⟨1, one_mem _, by rwa [one_mulVec]⟩
    | succ k ih =>
      obtain ⟨u, u1, primrecGtUnpair⟩ := ih
      obtain ⟨w, hw⟩ : ∃ w, u *ᵥ y = h + w := ⟨_, (add_sub_cancel _ _).symm⟩
      rw [hw, add_sub_cancel_left] at primrecGtUnpair
      obtain ⟨t, t1, t2⟩ := γ.subMemSubmodule_4 (y := fun a => Ring.inverse (d a) * w a) fun a b => mul_eq_zero_of_right _ (primrecGtUnpair a b)
      refine ⟨_, mul_mem t1 u1, ?_⟩
      convert add_mem (submoduleMembership_10 t2 h0 (by rintro v a _ rfl; rwa [add_zero])) (submoduleMembership_10 (γ.lamIff.1 t1).2 primrecGtUnpair fun v a z b =>
        (⟨add_mem a.1 b.1, by have := a.2; have := b.2; rw [add_dotProduct]; push_cast; omega⟩ : _ ∈ mvPolynomialInProof_3 Λ ν (k + 1))) using 1
      rw [← mulVec_mulVec, hw, sub_mulVec _ (ad _ _ _), mulVecDotProductEq, hd, show diagonal d *ᵥ _ = w from funext fun a => ?_]
      · simp only [sub_mulVec, one_mulVec, mulVec_add]; abel
      by_cases f : H.wt a ∈ mvPolynomialInProof_3 Λ ν k
      · rw [mulVec_diagonal, Ring.mul_inverse_cancel_left _ _ (hu a ⟨f.1, (Int.natCast_nonneg k).trans_lt f.2⟩)]
      · simp [mulVec_diagonal, primrecGtUnpair a f]
  obtain ⟨k, hk⟩ := Finite.exists_le fun a => (H.wt a ⬝ᵥ ν).toNat
  exact (this k).imp fun u a => ⟨a.1, sub_eq_zero.1 (funext fun b => a.2 b fun c => by have := c.2; have := hk b; omega)⟩
theorem StdIsUnitSepData.idealMemAdjoin (γ : StdIsUnitSepData H R) : ∃ h d : MatrixMvPolynomialCondition n R, ad H.L R h = diagonal d ∧ h ∈ submoduleInProof_108 H R {0} ∧ (∀ a, H.wt a ≠ 0 → IsUnit (d a)) ∧
    ∀ a b, H.wt a ≠ H.wt b → IsUnit (d a - d b) := by
  obtain ⟨μ, hμ⟩ := γ.sep
  obtain ⟨h, e⟩ := γ.valuationBound_6 (singleIdentity_22 fun k => (μ k : R))
  refine ⟨h, fun a => ((H.wt a ⬝ᵥ μ : ℤ) : R), by simp [← e, ringHomEqSupport, dotProduct], fun _ => γ.valueEqZero_7 (e ▸ submoduleMembership_24 _), fun a f => ?_,
    fun a b f => by simpa using hμ a b f⟩
  obtain ⟨b, _, _, c⟩ := γ.hasFDerivAtIdentity.existsTop_2 f
  have := hμ a b fun t => by have := c.j2Impl; rw [← t, c.two] at this; omega
  rw [c.existsCharZeroIsAlgClosed, neg_dotProduct, sub_neg_eq_add, ← two_mul, Int.cast_mul] at this
  exact isUnit_of_mul_isUnit_right this
theorem StdIsUnitSepData.polynomialIdentity_2 (γ : StdIsUnitSepData H R) (hm : MvPolynomialIsHomogeneousCondition H.L g) (e : g * g' = 1) (hs : g ∈ submoduleInProof_7 H R Λ)
    (surjectiveMulVec : ∀ v, ∃ y ∈ submoduleInProof_108 H R (Bp ν)ᶜ, g *ᵥ y - v ∈ submoduleInProof_108 H R (Bp ν)) (inj : ∀ y ∈ submoduleInProof_108 H R (Bp ν)ᶜ, g *ᵥ y ∈ submoduleInProof_108 H R (Bp ν) → y = 0) :
    ∃ u ∈ mvPolynomialInProof_6 H Λ ⊤ ν, ∃ u' ∈ mvPolynomialInProof_6 H Λ ⊤ ν, u * u' = 1 ∧ u * g ∈ intermediateFieldAlgebraicClosure H R (Bp ν)ᶜ ∧ g' * u' ∈ intermediateFieldAlgebraicClosure H R (Bp ν)ᶜ := by
  obtain ⟨h, d, hd, h0, d1, d2⟩ := γ.idealMemAdjoin
  obtain ⟨y0Impl, a1, a2⟩ := surjectiveMulVec h
  obtain ⟨y, b1Impl, b2Impl, b3Impl⟩ := vMemSubmodule_4 (H := H) Λ y0Impl
  obtain ⟨u, u1, primrecGtUnpair⟩ := γ.valuationIdentity_10 (y := g *ᵥ y) (Λ := Λ) (ν := ν) hd h0 (fun a f => d1 a (vNeZero f)) fun a f => by
    by_cases t : H.wt a ∈ Λ
    · rw [← sub_add_cancel y y0Impl, mulVec_add, add_sub_assoc, Pi.add_apply, a2 a fun c => f ⟨t, c⟩, add_zero]
      exact submoduleMembership_10 (S'' := (Λ : Set _)ᶜ) hs b2Impl (fun v c w p q => p ((add_mem_cancel_left c).1 q)) a (not_not.2 t)
    · rw [Pi.sub_apply, submoduleMembership_10 hs b1Impl (fun _ p _ q => add_mem p q) a t, h0 a fun c => t (c ▸ zero_mem Λ), sub_zero]
  obtain ⟨u', wittVector, u4, hNLeT_2⟩ := γ.invInv u1
  have e1 : g' * u' * (u * g) = 1 := by rw [mul_assoc, ← mul_assoc u', hNLeT_2, one_mul, mul_eq_one_comm.1 e]
  have hInjectiveEqBy_10 : ∀ y ∈ submoduleInProof_108 H R (Bp ν)ᶜ, (u * g) *ᵥ y ∈ submoduleInProof_108 H R (Bp ν) → y = 0 := fun y a b => inj y a (by
    have := (gMembership_3 (γ.uMemSubmodule wittVector)).1 _ b
    rwa [mulVec_mulVec, ← mul_assoc, hNLeT_2, one_mul] at this)
  have k : g' * u' ∈ intermediateFieldAlgebraicClosure H R (Bp ν)ᶜ := mulIff_4.2 fun a b p q => by
    obtain ⟨z, z1Impl, z2Impl⟩ := surjectiveMulVec (u' *ᵥ Pi.single b 1)
    replace z2Impl := (gMembership_3 (γ.uMemSubmodule u1)).1 _ z2Impl
    rw [mulVec_sub, mulVec_mulVec, mulVec_mulVec, u4, one_mulVec] at z2Impl
    have powMemAddSubmonoid : ∀ s, ((u * g) *ᵥ (ad H.L R y *ᵥ z - d b • z)) s = (d s - d b) * ((u * g) *ᵥ z - Pi.single b 1 : MatrixMvPolynomialCondition n R) s := fun s => by
      rw [mulVec_sub, ((γ.lamIff.1 u1).1.mul hm).colIdentity, ← mulVec_mulVec y, primrecGtUnpair, hd, mulVec_smul]
      generalize (u * g) *ᵥ z = t
      by_cases f : s = b <;> simp [f, mulVec_diagonal, sub_mul]
    rw [hInjectiveEqBy_10 _ (sub_mem (submoduleMembership_10 (submoduleMembership_7 (b3Impl _ a1)) z1Impl fun v p w q => by
      simp only [Bp, Set.mem_compl_iff, Set.mem_setOf_eq, add_dotProduct] at p q ⊢; omega) (Submodule.smul_mem _ _ z1Impl))
      fun s f => by rw [powMemAddSubmonoid, z2Impl s f, mul_zero], mulVec_zero] at powMemAddSubmonoid
    have := congrArg ((g' * u') *ᵥ ·) (sub_eq_zero.1 (valueEqZero_264 z2Impl fun s f =>
      (d2 s b fun t => f (t ▸ q)).mul_right_eq_zero.1 (powMemAddSubmonoid s).symm))
    simp only [mulVec_mulVec, e1, one_mulVec] at this
    simpa [z1Impl a p] using (congrFun this a).symm
  refine ⟨u, u1, u', wittVector, u4, fun z a => ?_, k⟩
  obtain ⟨v, v1, v2, -⟩ := vMemSubmodule_4 (H := H) (Bp ν)ᶜ ((u * g) *ᵥ z)
  rwa [← sub_eq_zero.1 (hInjectiveEqBy_10 _ (sub_mem (k v v1) a) (by
    rwa [mulVec_sub, mulVec_mulVec, mul_eq_one_comm.1 e1, one_mulVec, ← compl_compl (Bp ν)])), mulVec_mulVec, mul_eq_one_comm.1 e1, one_mulVec]

theorem sumEqElim (f : Fin n → R) (e : ∀ b, H.wt b ∈ Bp (-ν) → f b = 0) : ∑ b, f b = ∑ b : {b // 0 ≤ H.wt b ⬝ᵥ ν}, f b := by
  rw [← Fintype.sum_subtype_add_sum_subtype (fun b => 0 ≤ H.wt b ⬝ᵥ ν) f,
    Finset.sum_eq_zero fun (b : {b // ¬0 ≤ H.wt b ⬝ᵥ ν}) _ => e b (by simpa [Bp] using b.2), add_zero]
theorem subgroupEquivEval {v : Fin l → ℤ} : v ∉ Bp (-ν) ↔ 0 ≤ v ⬝ᵥ ν := by simp [Bp]
theorem leadIdentity_3 (e : g ∈ intermediateFieldAlgebraicClosure H R (Bp (-ν)) ∨ g' ∈ intermediateFieldAlgebraicClosure H R (Bp (-ν))ᶜ) : lead H ν (g * g') = lead H ν g * lead H ν g' := by
  rw [lead, lead, lead, ← det_mul]
  exact congrArg _ (Matrix.ext fun a b => sumEqElim _ fun c f => e.elim (fun e => mul_eq_zero_of_left (mulIff_4.1 e _ _ (subgroupEquivEval.2 a.2) f) _)
    fun e => mul_eq_zero_of_right _ (mulIff_4.1 e _ _ (not_not.2 f) (subgroupEquivEval.2 b.2)))
theorem subLeMvPolynomial : lead H ν (1 : FlipCondition n R) = 1 := by rw [lead, submatrix_one _ Subtype.val_injective, det_one]
theorem isUnitLead_2 (e : g * g' = 1) (f : g ∈ intermediateFieldAlgebraicClosure H R (Bp (-ν)) ∨ g ∈ intermediateFieldAlgebraicClosure H R (Bp (-ν))ᶜ) : IsUnit (lead H ν g) :=
  f.elim (fun f => IsUnit.of_mul_eq_one _ (by rw [← leadIdentity_3 (Or.inl f), e, subLeMvPolynomial]))
    fun f => IsUnit.of_mul_eq_one_right _ (by rw [← leadIdentity_3 (Or.inr f), mul_eq_one_comm.1 e, subLeMvPolynomial])
theorem leadIdentity {R' : Type} [CommRing R'] (φ : R →+* R') (g : FlipCondition n R) : φ (lead H ν g) = lead H ν (φ.mapMatrix g) :=
  φ.map_det _
theorem StdIsUnitSepData.factorialBound (γ : StdIsUnitSepData H R) (hm : MvPolynomialIsHomogeneousCondition H.L g) (e : g * g' = 1) (hs : g ∈ submoduleInProof_7 H R Λ) (hs' : g' ∈ submoduleInProof_7 H R Λ) (hl : IsUnit (lead H ν g)) :
    ∃ u ∈ mvPolynomialInProof_6 H Λ ⊤ (-ν), ∃ u' ∈ mvPolynomialInProof_6 H Λ ⊤ ν, ∃ m, Lie.IsUnitCondition H.L m ∧ g = u * m * u' ∧
      ∀ a b, (H.wt a ⬝ᵥ ν).sign ≠ (H.wt b ⬝ᵥ ν).sign → m a b = 0 := by
  have l1 := (isUnit_iff_isUnit_det _).2 hl
  have l2Impl : ∀ y ∈ submoduleInProof_108 H R (Bp (-ν))ᶜ, ∀ a : {b // 0 ≤ H.wt b ⬝ᵥ ν}, (g *ᵥ y) a = (g.submatrix (fun i : {b // 0 ≤ H.wt b ⬝ᵥ ν} => i.1)
      (fun i : {b // 0 ≤ H.wt b ⬝ᵥ ν} => i.1) *ᵥ fun b => y b) a := fun y p a => sumEqElim _ fun b f => mul_eq_zero_of_right _ (p b (not_not.2 f))
  obtain ⟨u, u1, u', primrecGtUnpair, wittVector, k1Impl, k2Impl⟩ := γ.polynomialIdentity_2 (ν := -ν) hm e hs (fun v => by
      obtain ⟨y, hy⟩ := mulVec_surjective_iff_isUnit.2 l1 fun b => v b
      have p : (fun b => if f : 0 ≤ H.wt b ⬝ᵥ ν then y ⟨b, f⟩ else 0) ∈ submoduleInProof_108 H R (Bp (-ν))ᶜ := fun b f => dif_neg (mt subgroupEquivEval.2 f)
      refine ⟨_, p, fun a f => sub_eq_zero.2 ((l2Impl _ p ⟨a, subgroupEquivEval.1 f⟩).trans ?_)⟩
      rw [show (fun b : {b // 0 ≤ H.wt b ⬝ᵥ ν} => _) = y from funext fun b => dif_pos b.2]
      exact congrFun hy _)
    fun y p q => valueEqZero_264 (fun a f => congrFun (mulVec_injective_of_isUnit l1 (a₁ := fun b => y b) (a₂ := 0) (funext fun b => by
      rw [← l2Impl y p, mulVec_zero]; exact q b (subgroupEquivEval.2 b.2))) ⟨a, subgroupEquivEval.1 f⟩) p
  have m1 := (γ.lamIff.1 u1).1.mul hm
  have e1 : u * g * (g' * u') = 1 := by rw [mul_assoc, ← mul_assoc g, e, one_mul, wittVector]
  have e2 := mul_eq_one_comm.1 e1
  have k3 := γ.matrixInProof_78 (S := Bp ν) m1 e1 (by simp [Bp]) k2Impl
  have k4 := γ.matrixInProof_78 (S := Bp ν) (m1.fderivIdentity e1) e2 (by simp [Bp]) k1Impl
  obtain ⟨w, w1Impl, w', w2Impl, submoduleExpSym, k5, k6⟩ := γ.polynomialIdentity_2 (ν := ν) (Λ := Λ) (m1.fderivIdentity e1) e2
    (mulMemSubmodule hs' (γ.submoduleBound_2 (gMembership_2 primrecGtUnpair)).2 fun _ a _ b => add_mem a b) (fun v => by
      obtain ⟨y, a, b, -⟩ := vMemSubmodule_4 (H := H) (Bp ν)ᶜ ((u * g) *ᵥ v)
      have := k4 _ (compl_compl (Bp ν) ▸ b)
      exact ⟨y, a, by rwa [mulVec_sub, mulVec_mulVec, e2, one_mulVec] at this⟩)
    fun y p q => valueEqZero_264 (by have := k3 _ q; rwa [mulVec_mulVec, e1, one_mulVec] at this) p
  have prodEqMul := m1.mul (γ.lamIff.1 w2Impl).1
  have submoduleInProof_20 := mul_eq_one_comm.1 submoduleExpSym
  have e3Impl : u * g * w' * (w * (g' * u')) = 1 := by rw [mul_assoc, ← mul_assoc w', submoduleInProof_20, one_mul, e1]
  refine ⟨u', primrecGtUnpair, w, w1Impl, _, ⟨IsUnit.of_mul_eq_one _ e3Impl, prodEqMul⟩, by
    rw [mul_assoc, mul_assoc, submoduleInProof_20, mul_one, ← mul_assoc, mul_eq_one_comm.1 wittVector, one_mul], fun a b f => by_contra fun t => f ?_⟩
  have q := fun {S} (k : _ ∈ intermediateFieldAlgebraicClosure H R S) (p : H.wt b ∈ S) => (by_contra fun c => t (mulIff_4.1 k a b c p) : H.wt a ∈ S)
  have q1Impl := q k6
  have q2Impl := q (γ.matrixInProof_78 (S := Bp (-ν)) prodEqMul e3Impl (by simp [Bp]) k5)
  have q3Impl := q (mul_mem k3 (gMembership_3 (γ.uMemSubmodule w2Impl)).1)
  have q4Impl := q (mul_mem k1Impl (gMembership_3 (γ.uMemSubmodule w2Impl)).2)
  simp only [Bp, Set.mem_compl_iff, Set.mem_setOf_eq, dotProduct_neg] at q1Impl q2Impl q3Impl q4Impl
  rcases lt_trichotomy (H.wt b ⬝ᵥ ν) 0 with c | c | c
  · rw [Int.sign_eq_neg_one_of_neg c, Int.sign_eq_neg_one_of_neg (by omega)]
  · rw [c, show H.wt a ⬝ᵥ ν = 0 by omega]
  · rw [Int.sign_eq_one_of_pos c, Int.sign_eq_one_of_pos (q3Impl c)]
theorem TwoFamGenSymData.isUnitLead (γ : TwoFamGenSymData H R) {A : Subring R} {u' m : FlipCondition n R} (hu : u ∈ mvPolynomialInProof_6 H Λ A (-ν)) (hu' : u' ∈ mvPolynomialInProof_6 H Λ A ν) (hm : IsUnit m)
    (e : ∀ a b, (H.wt a ⬝ᵥ ν).sign ≠ (H.wt b ⬝ᵥ ν).sign → m a b = 0) : IsUnit (lead H ν (u * m * u')) := by
  have k1Impl := (gMembership_3 (γ.uMemSubmodule hu)).1
  have k2Impl := (gMembership_3 (γ.uMemSubmodule hu')).2
  rw [leadIdentity_3 (Or.inr k2Impl), leadIdentity_3 (Or.inl k1Impl)]
  exact ((isUnitLead_2 (γ.invInv hu).choose_spec.2.1 (Or.inl k1Impl)).mul (isUnitLead_2 hm.exists_right_inv.choose_spec (Or.inl
    (mulIff_4.2 fun a b p q => e a b fun t => (subgroupEquivEval.1 p).not_gt (Int.sign_eq_neg_one_iff_neg.1 (t.trans
      (Int.sign_eq_neg_one_of_neg (by simpa [Bp] using q)))))))).mul (isUnitLead_2 (γ.invInv hu').choose_spec.2.1 (Or.inr k2Impl))

theorem diagonalIdentity_10 (hy : y ∈ submoduleInProof_108 H R {0}) : ad H.L R y = diagonal fun a => ∑ i, y i * H.L.c i a a := by
  ext a b
  by_cases e : a = b
  · simp [e, ad, Matrix.sum_apply]
  rw [diagonal_apply_ne _ e, ad, Matrix.sum_apply]
  refine Finset.sum_eq_zero fun i _ => (em (H.wt i = 0)).elim (fun f => ?_) fun f => by simp [hy i f]
  obtain ⟨z, hz⟩ := Submodule.mem_span_singleton.1 (H.isCartanSubalgebraInProof i b f)
  simp [show H.L.c i a b = 0 by simpa [derivativeEqCoeff, e] using (congrFun hz a).symm]
theorem TwoFamGenSymData.subMulVecSubEqZeroEq (γ : TwoFamGenSymData H R) (hu : u ∈ mvPolynomialInProof_6 H Λ ⊤ ν) (hy : y ∈ submoduleInProof_108 H R {0}) {a} (e : H.wt a = 0) : (u *ᵥ y) a = y a := by
  simpa [sub_mulVec, sub_eq_zero] using submoduleMembership_10 (γ.lamIff.1 hu).2 hy (by rintro v b _ rfl; rwa [add_zero]) a fun c => vNeZero c e
theorem StdIsUnitSepData.idealIdentity_2 (γ : StdIsUnitSepData H R) {R' : Type} [CommRing R'] (φ : R →+* R') [IsLocalHom φ] (r : ∀ a, H.wt a ≠ 0 → H.wt a ⬝ᵥ ρ ≠ 0)
    (hm : MvPolynomialIsHomogeneousCondition H.L g) (e : g * g' = 1) (hs : g ∈ submoduleInProof_7 H R Λ) (hs' : g' ∈ submoduleInProof_7 H R Λ) (h1 : φ.mapMatrix g = 1) :
    ∃ u ∈ mvPolynomialInProof_6 H Λ ⊤ (-ρ), ∃ u' ∈ mvPolynomialInProof_6 H Λ ⊤ ρ, ∃ m, Lie.IsUnitCondition H.L m ∧ g = u * m * u' ∧ m ∈ submoduleInProof_7 H R {0} := by
  obtain ⟨u, u1, w, w1Impl, m, m1, rfl, prodEqMul⟩ := γ.factorialBound (ν := ρ) hm e hs hs' (isUnit_of_map_unit φ _ (by rw [leadIdentity, h1, subLeMvPolynomial]; exact isUnit_one))
  refine ⟨u, u1, w, w1Impl, m, m1, rfl, fun a b f => ?_⟩
  obtain ⟨h, d, hd, h0, -, d2⟩ := γ.idealMemAdjoin
  obtain ⟨w', w2Impl, submoduleExpSym, -⟩ := γ.invInv w1Impl
  have h2 : m *ᵥ h ∈ submoduleInProof_108 H R {0} := submoduleMembership_103 (fun a b p q => prodEqMul a b (by simpa [show H.wt b = 0 from q] using r a p)) h0
  have h3 : ∀ i, φ ((m *ᵥ h) i) = φ (h i) := fun i => (em (H.wt i = 0)).elim (fun c => by
    rw [← γ.subMulVecSubEqZeroEq u1 h2 c, ← γ.subMulVecSubEqZeroEq w2Impl h0 c, mulVec_mulVec, ← mul_one (u * m), ← submoduleExpSym, ← mul_assoc, ← mulVec_mulVec,
      φ.map_mulVec, ← φ.mapMatrix_apply, h1, one_mulVec, Function.comp]) fun c => by rw [h2 i c, h0 i c]
  have h4 := congrFun₂ (m1.2 h) a b
  rw [diagonalIdentity_10 h2, hd, mul_diagonal, diagonal_mul, mul_comm, eq_comm, ← sub_eq_zero, ← sub_mul] at h4
  refine (isUnit_of_map_unit φ _ ?_).mul_right_eq_zero.1 h4
  convert (d2 a b (sub_ne_zero.1 f)).map φ using 1
  simp only [map_sub, congrFun (diagonal_injective (hd.symm.trans (diagonalIdentity_10 h0))) a, map_sum, map_mul, h3]

end PureShimura.ChevalleyGroups
