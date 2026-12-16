import P.PadicFrobeniusMethod.ChevalleyCartanDecomposition.SubringIsUnitCondition
set_option autoImplicit false
noncomputable section
namespace PureShimura.ChevalleyGroups
open Matrix PureShimura.L
open SubgroupZModCondition (SingleSubmoduleSpanCoprimeData)
variable {n l : ℕ} {H : SingleSubmoduleSpanCoprimeData n l} {R : Type} [CommRing R]
open Decompositions (ProjectiveVarietiesCondition diagonalFMembershipDiagonal StdIsUnitSepKaData subringPadicAlgCl)
open IsLocalRing
variable {Λ : LtImpl l} {g g' θ θ' M : FlipCondition n R} {y z : MatrixMvPolynomialCondition n R} {J : Ideal R}

open Classical in
variable (H R Λ) in
def idealInProof_3 (b : Fin n) : FlipCondition n R := diagonal fun a => if H.wt a - H.wt b ∈ Λ then 1 else 0
theorem submoduleIff_23 : g ∈ submoduleInProof_7 H R Λ ↔ ∀ b, g * idealInProof_3 H R Λ b = idealInProof_3 H R Λ b * g :=
  ⟨fun h b => Matrix.ext fun p q => by
    rw [idealInProof_3, mul_diagonal, diagonal_mul, mul_comm]
    by_cases c : H.wt p - H.wt q ∈ Λ
    · have e : H.wt p - H.wt b ∈ Λ ↔ H.wt q - H.wt b ∈ Λ := by rw [← sub_add_sub_cancel _ (H.wt q)]; exact add_mem_cancel_left c
      exact (em (H.wt q - H.wt b ∈ Λ)).elim (fun d => by rw [if_pos d, if_pos (e.2 d)]) fun d => by rw [if_neg d, if_neg (mt e.1 d)]
    · rw [h p q c, mul_zero, mul_zero],
  fun h p q (c : _ ∉ Λ) => by
    have := congrFun₂ (h q) p q
    rwa [idealInProof_3, mul_diagonal, diagonal_mul, if_neg c, if_pos (by simp), mul_one, zero_mul] at this⟩
theorem mulIdentity_1405 {P : FlipCondition n R} (e : g * g' = 1) (h : g * P = P * g) : g' * P = P * g' := by
  rw [← mul_one (g' * P), ← e, mul_assoc, ← mul_assoc P, ← h, ← mul_assoc, ← mul_assoc, mul_eq_one_comm.1 e, one_mul]
theorem submoduleMembership_68 (e : g * g' = 1) (h : g ∈ submoduleInProof_7 H R Λ) : g' ∈ submoduleInProof_7 H R Λ := submoduleIff_23.2 fun b => mulIdentity_1405 e (submoduleIff_23.1 h b)
theorem StdIsUnitSepData.mulMemSubmodule_34 (γ : StdIsUnitSepData H R) (hm : MvPolynomialIsHomogeneousCondition H.L θ) (e : θ * θ' = 1) (k : θ ∈ intermediateFieldAlgebraicClosure H R Λ) (hg : g ∈ G H Λ ⊤) : θ * g * θ' ∈ submoduleInProof_7 H R Λ :=
  submoduleIff_23.2 fun b => by
    have e' := mul_eq_one_comm.1 e
    have q : ∀ y ∈ submoduleInProof_108 H R Λ, Commute (ad H.L R y) (θ' * idealInProof_3 H R Λ b * θ) := fun y a => by
      rw [Commute, SemiconjBy, mul_assoc _ θ, hm, mul_assoc θ' _ (_ * θ), ← mul_assoc (idealInProof_3 H R Λ b), ← submoduleIff_23.1 (submoduleMembership_7 (k y a)), hm.singleIdentity_3 e]
      simp only [← mul_assoc, e', one_mul]
    have := Decompositions.submonoidOneIdentity (P := fun g => Commute g (θ' * idealInProof_3 H R Λ b * θ)) (fun u _ => Matrix.ext fun p r => by
      obtain ⟨h, d, hd, h0, -, d2⟩ := γ.idealMemAdjoin
      have := congrFun₂ (q h fun a c => h0 a fun f => c (f ▸ zero_mem Λ)).eq p r
      rw [hd, mul_diagonal, diagonal_mul, mul_comm _ (d r), ← sub_eq_zero, ← sub_mul] at this
      rw [Decompositions.logBound_4, mul_diagonal, diagonal_mul, mul_comm]
      exact (em (H.wt p = H.wt r)).elim (fun c => by rw [c]) fun c => by rw [(d2 p r c).mul_right_eq_zero.1 this, zero_mul, zero_mul])
      (fun i _ c a _ => ((Commute.one_left _).add_left ((q _ (singleMemSubmodule_3 c)).smul_left _)).add_left (((q _ (singleMemSubmodule_3 c)).pow_left 2).smul_left _))
      (fun _ _ => Commute.mul_left) hg
    rw [← mul_one (_ * idealInProof_3 H R Λ b), ← e, mul_assoc θ g, mul_assoc θ, mul_assoc g, mul_assoc θ, ← mul_assoc _ θ θ', mul_assoc g, this.eq]
    simp only [← mul_assoc, e, one_mul]
variable (H Λ J) in
def submoduleInProof_336 : Submodule R (MatrixMvPolynomialCondition n R) := submoduleInProof_108 H R Λ ⊓ .pi Set.univ fun _ => J
theorem singleIdentityFinCasesEq (h : ∀ i, y i ∈ J) (a b) : ad H.L R y a b ∈ J := by
  rw [ad, Matrix.sum_apply]; exact sum_mem fun i _ => J.mul_mem_right _ (h i)
theorem submoduleMembership_69 (σ : R →+* R) (s : ∀ b ∈ J, σ b ∈ J) (k : θ ∈ intermediateFieldAlgebraicClosure H R Λ) (h : y ∈ submoduleInProof_336 H Λ J) : θ *ᵥ (σ ∘ y) ∈ submoduleInProof_336 H Λ J :=
  ⟨k _ (submoduleMembership_39 σ h.1), fun a _ => show ∑ b, θ a b * σ (y b) ∈ J from J.sum_mem fun b _ => J.mul_mem_left _ (s _ (h.2 b trivial))⟩
section
variable (hJImpl : ∀ a ∈ J, ∀ b ∈ J, a * b = 0)
include hJImpl
theorem zzImpl {N : FlipCondition n R} (h : ∀ a b, M a b ∈ J) (h' : ∀ a b, N a b ∈ J) : M * N = 0 :=
  Matrix.ext fun _ _ => Matrix.mul_apply.trans (Finset.sum_eq_zero fun _ _ => hJImpl _ (h _ _) _ (h' _ _))
theorem coeffEqConstantCoeff_4 (h : y ∈ submoduleInProof_336 H Λ J) (h' : z ∈ submoduleInProof_336 H Λ J) : (1 + ad H.L R y) * (1 + ad H.L R z) = 1 + ad H.L R (y + z) := by
  rw [mul_add, mul_one, add_mul, one_mul, zzImpl hJImpl (singleIdentityFinCasesEq fun i => h.2 i trivial) (singleIdentityFinCasesEq fun i => h'.2 i trivial), add_zero, addIdentity_2, add_assoc]
theorem addIffMul_2 (h : ∀ a b, M a b ∈ J) (y) : (1 + M) * ad H.L R y = ad H.L R ((1 + M) *ᵥ y) * (1 + M) ↔
    ad H.L R (M *ᵥ y) = M * ad H.L R y - ad H.L R y * M := by
  rw [add_mulVec, one_mulVec, addIdentity_2, add_mul, add_mul, mul_add, mul_add, one_mul, mul_one, mul_one,
    zzImpl hJImpl (singleIdentityFinCasesEq (y := M *ᵥ y) fun i => show ∑ b, M i b * y b ∈ J from J.sum_mem fun b _ => J.mul_mem_right _ (h i b)) h, add_zero, add_assoc, add_right_inj, eq_sub_iff_add_eq', eq_comm]
theorem StdIsUnitSepData.gEqAdd_3 (γ : StdIsUnitSepData H R) (hg : g ∈ submoduleInProof_11 H R Λ.toAddSubmonoid) (h : ForAllDataStdCondition J g 1) : ∃ y ∈ submoduleInProof_336 H Λ J, g = 1 + ad H.L R y := by
  obtain ⟨y, e⟩ := γ.valuationBound_6 fun i => (addIffMul_2 hJImpl h _).1 (by rw [add_sub_cancel]; exact hg.1 _)
  refine ⟨y, ⟨fun _ => γ.valueEqZero_7 (e ▸ sub_mem hg.2 (diagonalMemSubmodule (zero_mem Λ) _)), fun i _ => Ideal.Quotient.eq_zero_iff_mem.1 (congrFun
    ((γ.map (Ideal.Quotient.mk J)).inj (y := Ideal.Quotient.mk J ∘ y) ?_) i)⟩, by rw [← e, add_sub_cancel]⟩
  rw [← algebraMapIdentity_2, ← e]; exact Matrix.ext fun a b => Ideal.Quotient.eq_zero_iff_mem.2 (h a b)
theorem StdIsUnitSepData.addMemTop (γ : StdIsUnitSepData H R) (δ : StdIsUnitSepKaData H R) (h : y ∈ submoduleInProof_336 H Λ J) : 1 + ad H.L R y ∈ G H Λ ⊤ := by
  have := isLocalHom_of_le_jacobson_bot J fun a b => Ideal.mem_jacobson_bot.2 fun c =>
    IsUnit.of_mul_eq_one (1 - a * c) (by linear_combination (-c * c) * hJImpl a b a b)
  have e := coeffEqConstantCoeff_4 hJImpl h (neg_mem h)
  rw [add_neg_cancel, valueEqZero, add_zero] at e
  have s := add_mem (diagonalMemSubmodule (zero_mem Λ) _ : (1 : FlipCondition n R) ∈ submoduleInProof_7 H R Λ) (submoduleMembership_7 h.1)
  refine γ.lift δ _ (Ideal.Quotient.mk_surjective (I := J)) (fun v => (addIffMul_2 hJImpl (singleIdentityFinCasesEq fun i => h.2 i trivial) v).2 (mulIdentity_3 _ _)) e s (submoduleMembership_68 e s) ?_
  rw [map_add, map_one, show (Ideal.Quotient.mk J).mapMatrix _ = 0 from Matrix.ext fun a b =>
    Ideal.Quotient.eq_zero_iff_mem.2 (singleIdentityFinCasesEq (fun i => h.2 i trivial) a b), add_zero]
  exact one_mem _
end
theorem idealIff_2 : ForAllDataStdCondition J g g' ↔ (Ideal.Quotient.mk J).mapMatrix g = (Ideal.Quotient.mk J).mapMatrix g' :=
  ⟨fun h => Matrix.ext fun a b => Ideal.Quotient.eq.2 (h a b), fun h a b => Ideal.Quotient.eq.1 (congrFun₂ h a b)⟩
variable (γ : StdIsUnitSepData H R) (δ : StdIsUnitSepKaData H R) (I : Ideal R) [IsAdicComplete I R]
include γ δ
theorem StdIsUnitSepData.mvPolynomialIffHyperfilter {p : ℕ → FlipCondition n R → Prop} (st : ∀ j, ∀ h ∈ G H Λ ⊤, p j h → ∃ h' ∈ G H Λ ⊤, p (j + 1) h' ∧ ForAllDataStdCondition (I ^ (j + 1)) h h')
    (hg : g ∈ G H Λ ⊤) (h0 : p 0 g) : ∃ h ∈ G H Λ ⊤, ForAllDataStdCondition I g h ∧ ∀ j, ∃ h', p j h' ∧ ForAllDataStdCondition (I ^ j) h' h := by
  choose! s s1 s2 s3Impl using st
  let f : ℕ → FlipCondition n R := fun j => j.rec g s
  have f1 : ∀ j, f j ∈ G H Λ ⊤ ∧ p j (f j) := fun j => j.rec ⟨hg, h0⟩ fun j a => ⟨s1 j _ a.1 a.2, s2 j _ a.1 a.2⟩
  have f2 := fun j => s3Impl j _ (f1 j).1 (f1 j).2
  choose h hh using fun a b => IsPrecomplete.prec' (I := I) (fun j => f j a b) ((AdicCompletion.isAdicCauchy_iff I R _).2 fun j =>
    SModEq.sub_mem.2 (by rw [smul_eq_mul, Ideal.mul_top]; exact Ideal.pow_le_pow_right j.le_succ (f2 j a b)))
  have f3Impl : ∀ j, ForAllDataStdCondition (I ^ j) (f j) (of h) := fun j a b => by simpa [SModEq.sub_mem] using hh a b j
  have f4 : ∀ j, (Ideal.Quotient.mk (I ^ j)).mapMatrix (of h) ∈ G H Λ ⊤ := fun j => idealIff_2.1 (f3Impl j) ▸ mapMatrixMemTop _ γ.two (f1 j).1
  have z : ∀ a : R, (∀ j, Ideal.Quotient.mk (I ^ j) a = 0) → a = 0 := fun a e => IsHausdorff.haus' (I := I) a fun j =>
    SModEq.zero.2 (by rw [smul_eq_mul, Ideal.mul_top]; exact Ideal.Quotient.eq_zero_iff_mem.1 (e j))
  have := isLocalHom_of_le_jacobson_bot (I ^ 1) ((pow_one I).trans_le (IsAdicComplete.le_jacobson_bot I))
  obtain ⟨h', e⟩ := ((isUnit_iff_isUnit_det _).2 (isUnit_of_map_unit (Ideal.Quotient.mk (I ^ 1)) (of h).det (by
    rw [RingHom.map_det]; exact (isUnit_iff_isUnit_det _).1 ((γ.map (Ideal.Quotient.mk _)).lieInProof_4 (f4 1)).1))).exists_right_inv
  have sh : of h ∈ submoduleInProof_7 H R Λ := fun a b c => z _ fun j => ((γ.map (Ideal.Quotient.mk _)).submoduleBound_2 (f4 j)).2 a b c
  refine ⟨of h, γ.lift δ _ Ideal.Quotient.mk_surjective (aevalInProof_4 fun i => sub_eq_zero.1 (Matrix.ext fun a b => z _ fun j => congrFun₂
    ((mapMatrixIdentity_14 (Ideal.Quotient.mk (I ^ j)) _ i).trans (sub_eq_zero.2 (((γ.map (Ideal.Quotient.mk _)).submoduleBound_2 (f4 j)).1 _))) a b)) e sh (submoduleMembership_68 e sh) (f4 1),
    pow_one I ▸ idealIff_2.2 ((idealIff_2.1 (f2 0)).trans (idealIff_2.1 (f3Impl 1))), fun j => ⟨_, (f1 j).2, f3Impl j⟩⟩
theorem StdIsUnitSepData.mulEqMapMatrix (σ : R →+* R) (hσ : ∀ a ∈ I, σ a ∈ I) (hm : MvPolynomialIsHomogeneousCondition H.L θ) (e : θ * θ' = 1) (k : θ ∈ intermediateFieldAlgebraicClosure H R Λ) (hg : g * θ' ∈ G H Λ ⊤)
    (bindEqAdd : ∀ (A : Type) [CommRing A] [Algebra R A] (J : Ideal A) (τ : A →+* A), Function.Surjective (algebraMap R A) →
      τ.comp (algebraMap R A) = (algebraMap R A).comp σ → (∀ a ∈ I, ∀ b ∈ J, a • b = 0) → (∀ a ∈ J, ∀ b ∈ J, a * b = 0) → (∀ b ∈ J, τ b ∈ J) →
      ∀ y ∈ submoduleInProof_336 H Λ J, ∀ h h' : FlipCondition n A, h * h' = 1 → h * (algebraMap R A).mapMatrix g * τ.mapMatrix h' = (1 + ad H.L A y) * (algebraMap R A).mapMatrix θ →
        ∃ z ∈ submoduleInProof_336 H Λ J, z + y = (algebraMap R A).mapMatrix θ *ᵥ (τ ∘ z))
    {h₀} (h0 : h₀ ∈ G H Λ ⊤) (h1 : ForAllDataStdCondition I (h₀ * g) (θ * σ.mapMatrix h₀)) : ∃ h ∈ G H Λ ⊤, ForAllDataStdCondition I h₀ h ∧ h * g = θ * σ.mapMatrix h := by
  have e' := mul_eq_one_comm.1 e
  have sp : ∀ j, I ^ j ≤ (I ^ j).comap σ := fun j => (Ideal.pow_right_mono (show I ≤ I.comap σ from hσ) j).trans (Ideal.le_comap_pow σ j)
  obtain ⟨h, a, b, c⟩ := γ.mvPolynomialIffHyperfilter δ I (p := fun j h => ForAllDataStdCondition (I ^ (j + 1)) (h * g) (θ * σ.mapMatrix h)) (fun j h a b => by
    let π := Ideal.Quotient.mk (I ^ (j + 2))
    have sj : Function.Surjective π := Ideal.Quotient.mk_surjective
    let τ := Ideal.quotientMap _ σ (sp (j + 2))
    have t : τ.comp π = π.comp σ := Ideal.quotientMap_comp_mk _
    have m : ∀ a, π a ∈ (I ^ (j + 1)).map π ↔ a ∈ I ^ (j + 1) := fun a => Ideal.mem_quotient_iff_mem (Ideal.pow_le_pow_right (by omega))
    have z : ∀ a ∈ I, ∀ b ∈ (I ^ (j + 1)).map π, π a * b = 0 := fun a p => sj.forall.2 fun b q =>
      Ideal.Quotient.eq_zero_iff_mem.2 (pow_succ' I (j + 1) ▸ Ideal.mul_mem_mul p ((m b).1 q))
    have z' : ∀ a ∈ (I ^ (j + 1)).map π, ∀ b ∈ (I ^ (j + 1)).map π, a * b = 0 := sj.forall.2 fun a p => z a (Ideal.pow_le_self (by omega) ((m a).1 p))
    obtain ⟨h', a1, a2, a3⟩ := γ.mulEqOne a
    have a4Impl := mapMatrixMemTop σ γ.two a1
    obtain ⟨y, y1Impl, y2⟩ := (γ.map π).gEqAdd_3 z' (g := π.mapMatrix (h * (g * θ') * (θ * σ.mapMatrix h' * θ'))) (Λ := Λ)
      ⟨mapMatrixInProof_6 π ((γ.submoduleBound_2 (mul_mem a hg)).1.mul ((hm.mul (γ.submoduleBound_2 a4Impl).1).mul (hm.fderivIdentity e))),
        mapMatrixMemSubmodule π (mulMemSubmodule (γ.submoduleBound_2 (mul_mem a hg)).2 (γ.mulMemSubmodule_34 hm e k a4Impl) (Decompositions.addMemMvPolynomialMem Λ))⟩ fun p q => by
      rw [← map_one π.mapMatrix, ← map_sub]
      refine (m _).2 (idealIff_2.2 ?_ p q)
      rw [← mul_assoc h, mul_assoc, mul_assoc θ, ← mul_assoc θ', e', one_mul, map_mul, idealIff_2.1 b, ← map_mul,
        Decompositions.mulEqOne_6 e (by rw [← map_mul, a2, map_one])]
    replace y2 : π.mapMatrix h * π.mapMatrix g * τ.mapMatrix (π.mapMatrix h') = (1 + ad H.L _ y) * π.mapMatrix θ := by
      rw [← y2, ofRealIdentity_4, t, ← ofRealIdentity_4, ← map_mul, ← map_mul, ← map_mul]
      simp only [mul_assoc, ← mul_assoc θ' θ, e', one_mul, mul_one]
    obtain ⟨v, v1, v2⟩ := bindEqAdd _ _ τ sj t z z' (sj.forall.2 fun b q => (m _).2 (sp _ ((m b).1 q))) y y1Impl _ _ (by rw [← map_mul, a2, map_one]) y2
    have := isLocalHom_of_le_jacobson_bot (I ^ (j + 2)) ((Ideal.pow_le_self (by omega)).trans (IsAdicComplete.le_jacobson_bot I))
    obtain ⟨r, r1, r2⟩ := gEqSubtype π γ.two sj ((γ.map π).addMemTop z' (δ.map π) v1)
    refine ⟨_, mul_mem r1 a, idealIff_2.2 (show π.mapMatrix _ = π.mapMatrix _ from ?_), idealIff_2.2 ?_⟩
    · rw [map_mul _ θ, ofRealIdentity_4, ← t, ← ofRealIdentity_4, ← mul_one (π.mapMatrix (r * h * g)), ← map_one (τ.comp π).mapMatrix, ← a3, ← ofRealIdentity_4]
      simp only [map_mul, r2, ← mul_assoc]
      rw [mul_assoc (1 + _), mul_assoc (1 + _), y2, ← mul_assoc, coeffEqConstantCoeff_4 z' v1 y1Impl, v2, map_add, map_one, algebraMapIdentity_2, mul_add, add_mul, mapMatrixInProof_6 π hm,
        one_mul, mul_one]
      rfl
    · rw [map_mul, idealIff_2.1 (show ForAllDataStdCondition _ r 1 from fun p q => (m _).1 ?_), map_one, one_mul]
      exact Set.mem_of_eq_of_mem (congrFun₂ (show π.mapMatrix (r - 1) = _ by rw [map_sub, r2, map_one, add_sub_cancel_left]) p q)
        (singleIdentityFinCasesEq (fun i => v1.2 i trivial) p q)) h0 ((pow_one I).symm ▸ h1)
  refine ⟨h, a, b, sub_eq_zero.1 (Matrix.ext fun p q => IsHausdorff.haus' (I := I) _ fun j => SModEq.zero.2 ?_)⟩
  obtain ⟨h', c1, c2⟩ := c j
  rw [smul_eq_mul, Ideal.mul_top]
  refine idealIff_2.2 ?_ p q
  rw [map_mul, map_mul, ← idealIff_2.1 c2, ← idealIff_2.1 (show ForAllDataStdCondition _ (σ.mapMatrix h') (σ.mapMatrix h) from fun p q => Set.mem_of_eq_of_mem (map_sub σ _ _).symm (Ideal.mem_comap.1 (sp j (c2 p q)))),
    ← map_mul, ← map_mul]
  exact idealIff_2.1 fun p q => Ideal.pow_le_pow_right j.le_succ (c1 p q)
omit γ δ

def dNotMemAdjoin (τ : R →+* R) (g : FlipCondition n R) : ℕ → FlipCondition n R
  | 0 => 1
  | m + 1 => g * τ.mapMatrix (dNotMemAdjoin τ g m)
theorem rangeIdentity_38 (τ : R →+* R) (g : FlipCondition n R) (m) : dNotMemAdjoin τ g m = ((List.range m).map fun j => g.map (τ ^ j : R →+* R)).prod := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [dNotMemAdjoin, ih, map_list_prod, List.range_succ_eq_map, List.map_cons, List.prod_cons, List.map_map, List.map_map]
    exact congrArg (fun f => g * ((List.range m).map f).prod) (funext fun j => by simp only [Function.comp, Nat.succ_eq_add_one, pow_succ']; rfl)
theorem mapMatrixIdentity_20 {A : Type} [CommRing A] {φ : R →+* A} {σ τ} (e : RingHom.comp τ φ = φ.comp σ) (g : FlipCondition n R) (m) :
    φ.mapMatrix (dNotMemAdjoin σ g m) = dNotMemAdjoin τ (φ.mapMatrix g) m := by
  induction m with
  | zero => exact map_one _
  | succ m ih => rw [dNotMemAdjoin, dNotMemAdjoin, map_mul, ofRealIdentity_4, ← e, ← ofRealIdentity_4, ih]
theorem mapMatrixIdentity_21 (τ : R →+* R) (e : θ * θ' = 1) (m) : dNotMemAdjoin τ (θ * g * τ.mapMatrix θ') m = θ * dNotMemAdjoin τ g m * (τ ^ m).mapMatrix θ' := by
  induction m with
  | zero => exact (((congrArg₂ _ (mul_one θ) rfl)).trans e).symm
  | succ m ih =>
    rw [dNotMemAdjoin, dNotMemAdjoin, ih, mul_assoc _ (τ.mapMatrix θ'), ← map_mul, ← mul_assoc θ', ← mul_assoc θ', mul_eq_one_comm.1 e, one_mul, map_mul, pow_succ', ← mul_assoc,
      mul_assoc θ]
    rfl
theorem lamGtAdd_3 (reg : IsOfFinAddOrderLinearIndependent) : ForAllDataIsLocalRingCondition := fun n l H σ => by
  obtain ⟨c1, c0, h1⟩ := existsIsUnitFactorial_4 reg σ
  obtain ⟨c2, -, h2⟩ := σ.existsIsUnitFactorial
  refine ⟨c1 + c2, by omega, fun Λ O _ _ _ _ τ e ζ ok euImpl pr z1Impl t1 t2 g hg hn => ?_⟩
  obtain ⟨γ, δ⟩ := h2 _ le_add_self O ok.unit'
  obtain ⟨γ', δ', coeffIffRange⟩ := h1 _ le_self_add _ (map_natCast (residue O) _ ▸ ok.unit'.map (residue O))
  have t3Impl : (RingHom.id _).comp (residue O) = (residue O).comp τ := RingHom.ext fun a => (Ideal.Quotient.eq.2 (t2 a)).symm
  have e0 : (e : ResidueField O) ≠ 0 := (map_natCast (residue O) _ ▸ euImpl.map (residue O)).ne_zero
  have : NeZero e := ⟨fun f => e0 (by simp [f])⟩
  rw [← rangeIdentity_38] at hn
  obtain ⟨h, a1, _, a2, u, a3, a4Impl, ackBound_2⟩ := γ'.mvPolynomialEqMul_2 δ' (coeffIffRange Λ) (mapMatrixMemTop _ γ.two hg)
  obtain ⟨z, -, rfl⟩ := Decompositions.coeffIff.1 a2
  obtain ⟨-, b1Impl, b2Impl⟩ := γ'.uIdentity_11 (one_mem _) (pow_mem a2 e) (pow_mem a3 e) (by
    have q : ∀ m, dNotMemAdjoin (RingHom.id _) ((residue O).mapMatrix g) m = (residue O).mapMatrix g ^ m := fun m =>
      m.rec rfl fun m ih => by rw [dNotMemAdjoin, ih, pow_succ']; rfl
    rw [one_mul, ← Commute.mul_pow ackBound_2, ← (γ'.lieInProof_4 a1).1.mul_left_inj, ← (SemiconjBy.pow_right a4Impl e).eq, ← q, ← mapMatrixIdentity_20 t3Impl, hn, map_one, mul_one, one_mul])
  obtain rfl : u = 1 := sub_eq_zero.1 (mEqZero_3 (H := H) (S := Λ) (ν := 1) fun j => j.rec (γ'.lamIff.1 a3).2 fun j ih => by
    have := subringInProof_39 (mulLeMax_3 (Decompositions.addMemMvPolynomialMem Λ) (sum_mem fun i (_ : i ∈ Finset.range e) => (γ'.lamIff.1 (pow_mem a3 i)).2) ih) (show j + 1 ≤ _ by omega)
    rwa [Finset.sum_sub_distrib, sub_mul, geom_sum_mul, b2Impl, sub_self, zero_sub, neg_mem_iff, Finset.sum_const, Finset.card_range, smul_mul_assoc,
      one_mul, ← Nat.cast_smul_eq_nsmul (ResidueField O), Submodule.smul_mem_iff _ e0] at this)
  choose ν _ hν using fun j => pr.eq_pow_of_pow_eq_one (ξ := (z j).1) (by
    obtain ⟨b, f⟩ := σ.base.1 j
    simpa [Decompositions.logBound_4, diagonal_pow, f, Decompositions.singleIdentity_13] using congrFun₂ b1Impl b b)
  replace a1 := gEqSubtype _ γ.two residue_surjective a1
  obtain ⟨h, a1, rfl⟩ := a1
  have z2Impl : Units.map τ ζ = ζ := Units.ext (Units.mul_inv_eq_one.1 (sub_eq_zero.1 ((isUnit_of_map_unit (residue O) _ (by
      have : residue O (τ ζ * ζ⁻¹.1) = 1 := by rw [map_mul, ← RingHom.comp_apply _ τ, ← t3Impl, RingHom.id_comp, ← map_mul, ζ.mul_inv, map_one]
      simpa only [map_sum, map_pow, this, one_geom_sum] using e0.isUnit)).mul_right_eq_zero.1 ((geom_sum_mul (τ ζ * ζ⁻¹.1) e).trans (by
        rw [mul_pow, ← map_pow, ← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val, inv_pow, z1Impl]; simp)))))
  obtain ⟨d, d1, d2, d3, mulLePow⟩ : ∃ d, d = H.finrankEqSubmodule (fun j => ν j) ζ ∧ d ∈ G H Λ ⊤ ∧ τ.mapMatrix d = d ∧ d ^ e = 1 :=
    ⟨_, rfl, gMembership (Decompositions.subringMembership_5 _ _), by rw [mapMatrixEqUnits, z2Impl], by rw [univIdentitySupIdentityEq, z1Impl, singleIdentity_10]⟩
  obtain ⟨d', valuationIdentity_8, valueEqZero_18, -⟩ := γ.mulEqOne d2
  obtain ⟨k, k1Impl, -, k2Impl⟩ := γ.mulEqMapMatrix δ (maximalIdeal O) τ (fun a b => by simpa using add_mem (t2 a) b) (γ.submoduleBound_2 d2).1 valueEqZero_18
    (fun _ a => submoduleMembership_10 (γ.submoduleBound_2 d2).2 a (Decompositions.addMemMvPolynomialMem Λ)) (mul_mem hg valuationIdentity_8) (fun A _ _ J ρ sj r1 _ addBound zMod_4 y y1Impl p p' p1 p2 => by
      have hAlgebraMapIdentity_133 := γ.map (algebraMap O A)
      have s2 := mapMatrixMemTop (algebraMap O A) γ.two d2
      have s3Impl := congrArg (algebraMap O A).mapMatrix d3
      have s4Impl := congrArg (algebraMap O A).mapMatrix mulLePow
      have cardGt := mapMatrixIdentity_21 (g := (algebraMap O A).mapMatrix g) ρ p1 e
      rw [p2, ← mapMatrixIdentity_20 r1, hn, map_one, mul_one, show ρ ^ e = 1 from RingHom.ext (sj.forall.2 fun a => by
        rw [RingHom.coe_pow, ← Function.Semiconj.iterate_right (fun a => (RingHom.congr_fun r1 a).symm) e a, ← RingHom.coe_pow, t1]; rfl)] at cardGt
      rw [ofRealIdentity_4, ← r1, ← ofRealIdentity_4] at s3Impl
      rw [map_pow, map_one] at s4Impl
      generalize (algebraMap O A).mapMatrix d = D at *
      let S : ℕ → MatrixMvPolynomialCondition n A := fun m => m.rec 0 fun _ v => y + D *ᵥ (ρ ∘ v)
      have S1 : ∀ m, S m ∈ submoduleInProof_336 H Λ J ∧ dNotMemAdjoin ρ ((1 + ad H.L A y) * D) m = (1 + ad H.L A (S m)) * D ^ m := fun m =>
        m.rec ⟨zero_mem _, by simp [dNotMemAdjoin, S, valueEqZero]⟩ fun m ih =>
          have a := submoduleMembership_69 ρ zMod_4 (fun _ a => submoduleMembership_10 (hAlgebraMapIdentity_133.submoduleBound_2 s2).2 a (Decompositions.addMemMvPolynomialMem Λ)) ih.1
          ⟨add_mem y1Impl a, by
            rw [dNotMemAdjoin, ih.2, map_mul, map_pow, s3Impl, map_add, map_one, algebraMapIdentity_2, mul_assoc, ← mul_assoc D, mul_add, (hAlgebraMapIdentity_133.submoduleBound_2 s2).1, mul_one,
              ← one_add_mul, ← mul_assoc, ← mul_assoc, coeffEqConstantCoeff_4 addBound y1Impl a, mul_assoc, pow_succ']⟩
      have S2Impl : S e = 0 := hAlgebraMapIdentity_133.inj (add_eq_left.1 (((S1 e).2.trans (by rw [s4Impl, mul_one])).symm.trans (cardGt.trans p1)))
      obtain ⟨r, hr⟩ := (map_natCast (algebraMap O A) e ▸ euImpl.map (algebraMap O A)).exists_left_inv
      have NumberFieldIndepConditionCondition := (Finset.sum_range_succ S e).symm.trans (Finset.sum_range_succ' S e)
      rw [S2Impl, show S 0 = 0 from rfl, add_zero, add_zero] at NumberFieldIndepConditionCondition
      refine ⟨-r • ∑ m ∈ Finset.range e, S m, Submodule.smul_mem _ _ (sum_mem fun m _ => (S1 m).1), ?_⟩
      rw [show ρ ∘ (-r • ∑ m ∈ Finset.range e, S m) = -r • ∑ m ∈ Finset.range e, ρ ∘ S m from funext fun i => by
        simp [left_inv_eq_right_inv (show ρ r * e = 1 by rw [← map_natCast ρ, ← map_mul, hr, map_one]) ((mul_comm _ _).trans hr)],
        mulVec_smul, mulVec_sum, NumberFieldIndepConditionCondition]
      simp only [S, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_add, ← Nat.cast_smul_eq_nsmul A, smul_smul, neg_mul, hr]
      module) a1 (idealIff_2.2 (show (residue O).mapMatrix _ = (residue O).mapMatrix _ by
        rw [map_mul, map_mul, a4Impl, mul_one, ofRealIdentity_4, ← t3Impl, d1, mapMatrixEqUnits, Decompositions.logBoundIdentity_2]
        exact congrArg (Decompositions.logBound_4 H · * _) (funext fun j => Units.ext (by simp [← hν]))))
  exact ⟨k, k1Impl, _, d1 ▸ k2Impl⟩

end PureShimura.ChevalleyGroups
