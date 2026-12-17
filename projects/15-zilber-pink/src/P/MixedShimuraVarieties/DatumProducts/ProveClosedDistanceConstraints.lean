import P.MixedShimuraVarieties.JacobiForms.Pull
import P.MixedShimuraVarieties.MixedCaseAssembly.C0Deriv
import P.SiegelThetaBounds.ThetaCharacteristics.IsLeftIsTranscendenceBasis

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace PureShimuraBounds.U.MapBindKerTheory
open PureShimura PureShimura.AdelicGaloisAction.RangeIsAlgClosedCondition Matrix MvPolynomial Function
open SiegelModularVarieties (IdealIndRenameBindData)
open SiegelModularVarieties.F (isHomogeneousIdentity)
variable {D E E' : Dt} {j : ℕ} {κ : Type}
section
variable (u : Fin j → κ → ℂ) (c : Fin j → κ)
theorem valuationEqOne_6 (i t) : ∏ l, u l (update c i t l) = (∏ l ∈ Finset.univ.erase i, u l (c l)) * u i t := by
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i), update_self]
  exact congrArg (· * _) (Finset.prod_congr rfl fun l m => by rw [update_of_ne (Finset.ne_of_mem_erase m)])
theorem rNeDistBound (c' : Fin j → κ) : (∏ l, u l (c' l)) * (∏ l, u l (c l)) ^ j = (∏ l, u l (c l)) * ∏ i, ∏ l, u l (update c i (c' i) l) := by
  rw [← Finset.prod_mul_distrib, ← Fin.prod_const, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [valuationEqOne_6, ← Finset.prod_erase_mul _ _ (Finset.mem_univ i)]; ring
variable {u}
theorem evalIffAeval {v : Fin j → κ → ℂ} (h : ∀ i, IdealIndRenameBindData (u i) (v i)) : IdealIndRenameBindData (fun c : Fin j → κ => ∏ i, u i (c i)) fun c => ∏ i, v i (c i) := by
  choose s n h using h
  exact ⟨∏ i, s i, Finset.prod_ne_zero_iff.2 fun i _ => n i, funext fun c => by simp [h, Finset.prod_mul_distrib]⟩
end
theorem cardIdentity [Fintype κ] {A B : Type} {X : Set A} {θ : A → κ → ℂ} {𝒯} (m : SiegelModularVarieties.F.ModelInProof X θ 𝒯) {Y : Set B} {π : B → Fin j → A}
    (h : ∀ z ∈ Y, ∀ i, π z i ∈ X) (h' : ∀ p, (∀ i, p i ∈ X) → ∃ z ∈ Y, π z = p) :
    ∃ finiteSet, SiegelModularVarieties.F.ModelInProof Y (fun z (c : Fin j → κ) => ∏ i, θ (π z i) (c i)) finiteSet := by
  classical
  refine ⟨Finset.univ.image fun p : (Fin j → κ) × (Fin j → 𝒯) => insert p.1 (Finset.univ.biUnion fun i => (p.2 i).1.image (update p.1 i)),
    fun z a => ?_, fun z a => ?_, ?_⟩
  · choose c n using fun i => ne_iff.1 (m.ne _ (h z a i))
    exact ne_iff.2 ⟨c, Finset.prod_ne_zero_iff.2 fun i _ => n i⟩
  · choose c n using fun i => ne_iff.1 (m.ne _ (h z a i))
    choose T t k using fun i => m.aevalIdentity_3 _ (h z a i)
    refine ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ (c, fun i => ⟨T i, t i⟩)), Finset.prod_ne_zero_iff.2 fun d o => ?_⟩
    simp only [Finset.mem_insert, Finset.mem_biUnion, Finset.mem_image] at o
    rcases o with rfl | ⟨i, -, s, o, rfl⟩
    · exact Finset.prod_ne_zero_iff.2 fun i _ => n i
    · rw [valuationEqOne_6 fun i => θ (π z i)]
      exact mul_ne_zero (Finset.prod_ne_zero_iff.2 fun i _ => n i) (Finset.prod_ne_zero_iff.1 (k i) s o)
  · rintro x - ⟨_, o, k⟩ r
    obtain ⟨⟨c, T⟩, -, rfl⟩ := Finset.mem_image.1 o
    rw [Finset.prod_ne_zero_iff] at k
    have n := k c (Finset.mem_insert_self _ _)
    choose p a s s0 hs using fun i => m.image (x ∘ update c i) (ne_iff.2 ⟨c i, by simpa using n⟩)
      ⟨_, (T i).2, Finset.prod_ne_zero_iff.2 fun t o => k _ (Finset.mem_insert_of_mem (Finset.mem_biUnion.2
        ⟨i, Finset.mem_univ _, Finset.mem_image_of_mem _ o⟩))⟩ fun l P q v => (eval_rename _ _ _).symm.trans
      (r l _ q.rename_isHomogeneous fun z b => by
        rw [eval_rename, show (fun c : Fin j → κ => ∏ i, θ (π z i) (c i)) ∘ update c i = (∏ l ∈ Finset.univ.erase i, θ (π z l) (c l)) • θ (π z i) from
          _root_.funext (valuationEqOne_6 (fun i => θ (π z i)) c i), RelAevalAllRelData.mvPolynomialIdentity_2 q, v _ (h z b i), mul_zero])
    obtain ⟨z, b, rfl⟩ := h' p a
    refine ⟨z, b, x c * (∏ i, s i) / x c ^ j, div_ne_zero (mul_ne_zero n (Finset.prod_ne_zero_iff.2 fun i _ => s0 i)) (pow_ne_zero _ n),
      _root_.funext fun d => ?_⟩
    have q := IsHomogeneous.prod Finset.univ _ _ fun i _ => isHomogeneous_X ℂ (update c i (d i))
    rw [Fin.sum_const, smul_eq_mul, mul_one] at q
    have := r _ _ (((isHomogeneous_X ℂ d).mul (isHomogeneous_X_pow c j)).sub ((isHomogeneous_X ℂ c).mul q)) fun z _ => by simp only [map_sub, map_mul, map_pow, map_prod, eval_X, rNeDistBound (fun i => θ (π z i)), sub_self]
    simp only [map_sub, map_mul, map_pow, map_prod, eval_X, sub_eq_zero, show ∀ i, x (update c i (d i)) = s i * θ (π z i) (d i) from
      fun i => congrFun (hs i) _, Finset.prod_mul_distrib] at this
    rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, mul_assoc, ← this, mul_div_cancel_right₀ _ (pow_ne_zero _ n)]
theorem isHomogeneousEqEval_2 [Fintype κ] {m : ℕ} {Q : MvPolynomial κ ℂ} {R : MvPolynomial (Fin j → κ) ℂ} (q : Q.IsHomogeneous m) (r : R.IsHomogeneous m) :
    ∃ H : MvPolynomial (Fin (j + 1) → κ) ℂ, H.IsHomogeneous m ∧
      ∀ x x', eval (fun c => x (c 0) * x' (Fin.tail c)) H = eval x Q * eval x' R := by
  obtain ⟨ι, _, c, a, h⟩ := AdelicGaloisAction.DeprecatedSepTheory.existsNumberFieldFinrank q
  obtain ⟨ι', _, c', a', h'⟩ := AdelicGaloisAction.DeprecatedSepTheory.existsNumberFieldFinrank r
  obtain ⟨H, k, e⟩ := AdelicGaloisAction.DeprecatedSepTheory.isHomogeneousEqSum (fun p : ι × ι' => c p.1 * c' p.2) fun p l => (Fin.cons (a p.1 l) (a' p.2 l) : Fin (j + 1) → κ)
  refine ⟨H, k, fun x x' => ?_⟩
  simp only [e, h, h', Fin.cons_zero, Fin.tail_cons, Finset.sum_mul_sum, Fintype.sum_prod_type, Finset.prod_mul_distrib, mul_mul_mul_comm]

section
variable (e : Fin j × Fin D.n ≃ Fin E.n)
def fromBlocksIdentity {R : Type} (p : Fin j → MatrixMvPolynomialCondition D.n R) : MatrixMvPolynomialCondition E.n R := fun k => p (e.symm k).1 (e.symm k).2
def submoduleInProof_12 : Prop := (∀ (R : Type) [CommRing R] x y, ad E.L R (fromBlocksIdentity e x) *ᵥ fromBlocksIdentity e y = fromBlocksIdentity e fun i => ad D.L R (x i) *ᵥ y i) ∧
  (∀ p, fromBlocksIdentity e p ∈ E.X ↔ ∀ i, p i ∈ D.X) ∧ E.y₀ = fromBlocksIdentity e fun _ => D.y₀
def mvPolynomialPolynomial_3 (θ : MatrixMvPolynomialCondition D.n ℝ → κ → ℂ) (z : MatrixMvPolynomialCondition E.n ℝ) (c : Fin j → κ) : ℂ := ∏ i, θ (fun a => z (e (i, a))) (c i)
theorem fromBlocksIdentity_6 {R : Type} (p : Fin j → MatrixMvPolynomialCondition D.n R) (i a) : fromBlocksIdentity e p (e (i, a)) = p i a := by simp [fromBlocksIdentity]
theorem zIdentity_53 {R : Type} (z : MatrixMvPolynomialCondition E.n R) : ∃ p, z = fromBlocksIdentity e p := ⟨fun i a => z (e (i, a)), funext fun k => by simp [fromBlocksIdentity]⟩
theorem prodIdentity_131 (θ : MatrixMvPolynomialCondition D.n ℝ → κ → ℂ) (p) : mvPolynomialPolynomial_3 e θ (fromBlocksIdentity e p) = fun c => ∏ i, θ (p i) (c i) := funext fun c => by simp only [mvPolynomialPolynomial_3, fromBlocksIdentity_6]
theorem submoduleInProof_12.c (h : submoduleInProof_12 e) (k l m) : E.L.c k l m = 0 ∨ ∃ a b d, E.L.c k l m = D.L.c a b d := by
  obtain ⟨⟨i, a⟩, rfl⟩ := e.surjective k
  obtain ⟨⟨i', b⟩, rfl⟩ := e.surjective l
  obtain ⟨⟨i'', d⟩, rfl⟩ := e.surjective m
  have s : ∀ i a, fromBlocksIdentity e (Pi.single i (Pi.single a (1 : ℤ))) = Pi.single (e (i, a)) 1 := fun i a => funext (e.surjective.forall.2 fun p => by
    rw [fromBlocksIdentity_6]; simp only [Pi.single_apply, ite_apply, EmbeddingLike.apply_eq_iff_eq, Prod.ext_iff, ite_and, Pi.zero_apply])
  have t : ∀ {n} (L : LieLattice n) a b d, (ad L ℤ (Pi.single a 1) *ᵥ Pi.single d 1) b = L.c a b d := fun L a b d => by
    simp [ad, Pi.single_apply, -zsmul_eq_mul]
  have := congrFun (h.1 ℤ (Pi.single i (Pi.single a 1)) (Pi.single i'' (Pi.single d 1))) (e (i', b))
  rw [s, s, t, fromBlocksIdentity_6] at this
  by_cases o : i' = i
  · by_cases o' : i' = i''
    · exact .inr ⟨a, b, d, by rw [this, ← o, ← o', Pi.single_eq_same, Pi.single_eq_same, t]⟩
    · exact .inl (by rw [this, Pi.single_eq_of_ne o', mulVec_zero]; rfl)
  · exact .inl (by rw [this, Pi.single_eq_of_ne o, L.valueEqZero, zero_mulVec]; rfl)
def integralBound : Fin D.n ⊕ Fin E.n ≃ Fin (j + 1) × Fin D.n where
  toFun := Sum.elim (fun a => (0, a)) fun k => ((e.symm k).1.succ, (e.symm k).2)
  invFun p := Fin.cases (.inl p.2) (fun i => .inr (e (i, p.2))) p.1
  left_inv := by rintro (a | k) <;> simp
  right_inv := by rintro ⟨i, a⟩; cases i using Fin.cases <;> simp
variable (e' : Fin (j + 1) × Fin D.n ≃ Fin E'.n)
theorem elimBoundIdentity_15 {R : Type} (p : Fin (j + 1) → MatrixMvPolynomialCondition D.n R) : fromBlocksIdentity e' p = elimBound_2 ((integralBound e).trans e') (p 0) (fromBlocksIdentity e (Fin.tail p)) :=
  uEqV_4 ((integralBound e).trans e') (fun _ => by rw [elimBoundEqElim]; exact fromBlocksIdentity_6 _ _ _ _) fun _ => by rw [elimBoundEqElim]; exact fromBlocksIdentity_6 _ _ _ _
theorem elimBoundEqCons {R : Type} (x : MatrixMvPolynomialCondition D.n R) (p) : elimBound_2 ((integralBound e).trans e') x (fromBlocksIdentity e p) = fromBlocksIdentity e' (Fin.cons x p) := (elimBoundIdentity_15 e e' (Fin.cons x p)).symm
variable {e e'}
theorem submoduleInProof_12.prodIdentity_2 (h : submoduleInProof_12 e) : AdelicGaloisAction.SubgroupZModCondition_2 ((integralBound e).trans e') ↔ submoduleInProof_12 e' := by
  refine ⟨fun k => ⟨fun R _ x y => ?_, fun p => ?_, ?_⟩, fun k => ⟨fun R _ x x' => toLin'.injective (LinearMap.ext fun y => ?_), fun x x' => ?_, ?_⟩⟩
  · rw [elimBoundIdentity_15 e, elimBoundIdentity_15 e, elimBoundIdentity_15 e, elimBoundIdentity_2 k, h.1]; rfl
  · rw [elimBoundIdentity_15 e, elimBoundIff k, h.2.1, Fin.forall_fin_succ]; rfl
  · rw [elimBoundIdentity_15 e, elimBoundIdentity_17 k, h.2.2]; rfl
  · obtain ⟨y, y', rfl⟩ := uEqElimBound ((integralBound e).trans e') y
    obtain ⟨p, rfl⟩ := zIdentity_53 e x'
    obtain ⟨q, rfl⟩ := zIdentity_53 e y'
    rw [toLin'_apply, toLin'_apply, elimBoundEq, elimBoundIdentity_3, inlIdentity_3, elimBoundEqCons, elimBoundEqCons, k.1, elimBoundIdentity_15 e, h.1]; rfl
  · obtain ⟨p, rfl⟩ := zIdentity_53 e x'
    rw [inlIdentity_3, elimBoundEqCons, k.2.1, h.2.1, Fin.forall_fin_succ]; rfl
  · rw [k.2.2, elimBoundIdentity_15 e, h.2.2]; rfl
end
theorem finrankEqSubmodule (D : Dt) (j : ℕ) : ∃ (E : Dt) (e : Fin j × Fin D.n ≃ Fin E.n), submoduleInProof_12 e := by
  induction j with
  | zero =>
    have m : (0 : MatrixMvPolynomialCondition 0 ℝ) ∈ pts ⟨Fin.elim0, (·.elim0), (·.elim0)⟩ := ⟨Subsingleton.elim _ _, by convert PosDef.one (n := Fin 0) (R := ℝ); exact Subsingleton.elim _ _⟩
    exact ⟨⟨0, _, 0, m⟩, Equiv.equivOfIsEmpty _ (Fin 0), fun _ _ _ _ => funext (·.elim0),
      fun p => ⟨fun _ => (·.elim0), fun _ => Set.mem_of_eq_of_mem (funext (·.elim0)) (mem_connectedComponentIn m)⟩, funext (·.elim0)⟩
  | succ j ih =>
    obtain ⟨E, e, h⟩ := ih
    obtain ⟨E', ε, k⟩ := pderivEqTotalDegree D E
    exact ⟨E', (integralBound e).symm.trans ε, h.prodIdentity_2.1 (by rwa [← Equiv.trans_assoc, Equiv.self_trans_symm, Equiv.refl_trans])⟩

variable (ch : N.EqvSymCondition) (cn : AutomorphicForms.BasisAevalIdentityCondition) (lv : F.CanonicalHeightsImpl) [Fintype κ] {θ : MatrixMvPolynomialCondition D.n ℝ → κ → ℂ} {k M : ℕ} (maxLeMaxRightMap : 3 ∣ M)
include ch cn lv maxLeMaxRightMap
theorem fderivIdentity (primeInProof : ∀ m f, D.subringInProof_4 M (k * m) f → ∃ P : MvPolynomial κ ℂ, P.IsHomogeneous m ∧ ∀ y ∈ D.X, f y = eval (θ y) P) (j : ℕ) :
    ∀ (E : Dt) (e : Fin j × Fin D.n ≃ Fin E.n), submoduleInProof_12 e → (∀ i, ∀ g ∈ D.castGtDet, (fun z : MatrixMvPolynomialCondition E.n ℝ => g fun a => z (e (i, a))) ∈ E.castGtDet) ∧
      (∀ m f, E.subringInProof_4 M (k * m) f → ∃ P : MvPolynomial _ ℂ, P.IsHomogeneous m ∧ ∀ z ∈ E.X, f z = eval (mvPolynomialPolynomial_3 e θ z) P) ∧
      ∀ p q, fromBlocksIdentity e q ∈ fixedFieldMemIcc (E.subMembership M) {fromBlocksIdentity e p} ↔ ∀ i, q i ∈ fixedFieldMemIcc (D.subMembership M) {p i} := by
  induction j with
  | zero =>
    intro E e _
    have := e.symm.isEmpty
    exact ⟨(·.elim0), fun m f _ => ⟨C (f 0) * X default ^ m, (isHomogeneous_X_pow _ _).C_mul _, fun z _ => by simp [mvPolynomialPolynomial_3, Subsingleton.elim z 0]⟩,
      fun p q => ⟨fun _ => (·.elim0), fun _ => ⟨1, one_mem _, _, rfl, Subsingleton.elim _ _⟩⟩⟩
  | succ j ih =>
    intro E' e' h'
    obtain ⟨E, e, h⟩ := finrankEqSubmodule D j
    obtain ⟨a, b, c⟩ := ih E e h
    have h := h.prodIdentity_2.2 h'
    refine ⟨fun i g m => ?_, fun m f u => ?_, fun p q => ?_⟩
    · cases i using Fin.cases with
      | zero => exact inlMembership h ch m
      | succ i => simpa [integralBound] using inrMembership h ch (a i g m)
    · obtain ⟨N, Q, R, ho, q⟩ := RelAevalAllRelData.mvPolynomialEqEval_4 D.X E.X θ (mvPolynomialPolynomial_3 e θ) (fun p q => f (elimBound_2 ((integralBound e).trans e') p q)) m m
        (fun q hq => primeInProof _ _ (subringGtElimBound_2 h ch lv maxLeMaxRightMap u cn hq)) fun p hp => b _ _ (subringGtElimBound h ch lv maxLeMaxRightMap u cn hp)
      choose H h1 h2 using fun i => isHomogeneousEqEval_2 (ho i).1 (ho i).2
      refine ⟨∑ i, H i, .sum _ _ _ fun i _ => h1 i, fun z o => ?_⟩
      obtain ⟨p, rfl⟩ := zIdentity_53 e' z
      rw [prodIdentity_131, elimBoundIdentity_15 e] at *
      rw [show f _ = _ from q _ ((elimBoundIff h _ _).1 o).1 _ ((elimBoundIff h _ _).1 o).2, map_sum]
      simp only [← h2, prodIdentity_131, Fin.prod_univ_succ]; rfl
    · rw [elimBoundIdentity_15 e, elimBoundIdentity_15 e, Fin.forall_fin_succ]
      refine .trans ⟨?_, ?_⟩ (and_congr_right fun _ => c (Fin.tail p) (Fin.tail q))
      · rintro ⟨γ, g, _, rfl, o⟩
        obtain ⟨α, s, β, t, rfl⟩ := (subMembershipIff_2 h lv maxLeMaxRightMap γ).1 g
        rw [arithmeticActionEqElimBound, elimBoundIff_2] at o
        exact ⟨⟨α, s, _, rfl, o.1⟩, β, t, _, rfl, o.2⟩
      · rintro ⟨⟨α, s, _, rfl, o⟩, β, t, _, rfl, o'⟩
        exact ⟨_, (subMembershipIff_2 h lv maxLeMaxRightMap _).2 ⟨α, s, β, t, rfl⟩, _, rfl, by rw [arithmeticActionEqElimBound, o, o']⟩
theorem invariantClosedIffHomogeneousZeroLocus (base : SubringBaseCondition) (evalGt : CharZeroFamCondition_2) (m0 : 0 < M) {𝒯} (B : D.Base M θ 𝒯) {e : Fin j × Fin D.n ≃ Fin E.n} (h : submoduleInProof_12 e) (W) :
    AdelicGaloisAction.submoduleResidueField E M W ↔ SiegelModularVarieties.F.ClosedImpl E.X (isHomogeneousIdentity (mvPolynomialPolynomial_3 e θ)) W := by
  obtain ⟨k, mvPolynomialInProof, primeInProof⟩ := B.full
  obtain ⟨a, b, c⟩ := fderivIdentity ch cn lv maxLeMaxRightMap (fun m f => (primeInProof m f).1) j E e h
  refine ⟨fun cl => ?_, ?_⟩
  · obtain ⟨r, Θ, 𝒮, A⟩ := base E M m0 maxLeMaxRightMap
    obtain ⟨T, hT, rfl⟩ := (evalGt E M _ Θ 𝒮 m0 maxLeMaxRightMap A W).2 cl
    obtain ⟨l, -, submoduleZMod⟩ := A.full
    have key : ∀ F ∈ T, ∃ G ∈ isHomogeneousIdentity (mvPolynomialPolynomial_3 e θ), ∀ z ∈ E.X, F z = 0 ↔ G z = 0 := fun F hF => by
      obtain ⟨i, P, hP, -, rfl⟩ := hT hF
      obtain ⟨Q, q, s⟩ := b (l * i) (fun u => eval (Θ u) (P ^ k)) (by
        rw [show k * (l * i) = l * (i * k) by ring]; exact (submoduleZMod _ _).2 ⟨_, hP.pow _, fun _ _ => rfl⟩)
      exact ⟨_, ⟨_, Q, q, fun _ => trivial, rfl⟩, fun z o => by simp only [← s z o, map_pow, pow_eq_zero_iff mvPolynomialInProof.ne']⟩
    choose! G hG hDLeG using key
    exact ⟨G '' T, by rintro _ ⟨F, a, rfl⟩; exact hG F a, Set.ext fun z => and_congr_right fun o =>
      (forall₂_congr fun F a => hDLeG F a z o).trans (by simp)⟩
  · rintro ⟨T, hT, rfl⟩
    refine ⟨⟨T, fun F o => ?_, rfl⟩, Set.Subset.antisymm ?_ (TorCondition.xInclusion _ _)⟩
    · obtain ⟨j, P, -, -, rfl⟩ := hT o
      exact secMemSubalgebra (s := mvPolynomialPolynomial_3 e θ) (fun d => AutomorphicForms.P.powGtMem ((AutomorphicForms.P.subalgebraInProof_6 E).prod_mem (t := Finset.univ) fun i _ => a i _ (B.differentiableAtGtTop (d i)))
        fun _ _ => by simp [mvPolynomialPolynomial_3]) P
    · rintro _ ⟨γ, g, z, ⟨o, t⟩, rfl⟩
      have o' := TorCondition.aevalMemO (((lv E M).1 γ).1 g).1 o
      refine ⟨o', fun F hF => ?_⟩
      obtain ⟨j, P, hP, -, rfl⟩ := hT hF
      obtain ⟨p, rfl⟩ := zIdentity_53 e z
      obtain ⟨q, w⟩ := zIdentity_53 e (arithmeticAction γ (fromBlocksIdentity e p))
      rw [w] at o' ⊢
      obtain ⟨s, -, hs⟩ := evalIffAeval fun i => (B.sep _ ((h.2.1 p).1 o i) _ ((h.2.1 q).1 o' i)).2
        (let ⟨δ, d, _, x, y⟩ := (c p q).1 ⟨γ, g, _, rfl, w.symm⟩ i; ⟨δ, d, x ▸ y⟩)
      have := t _ hF
      simp only [prodIdentity_131] at this ⊢
      rw [hs, RelAevalAllRelData.mvPolynomialIdentity_2 hP, this, mul_zero]
theorem modelIffSubMembership (base : SubringBaseCondition) (evalGt : CharZeroFamCondition_2) (dq : SiegelModularVarieties.GaloisOrbitLemmas.SubfieldCountableCondition_3) (m0 : 0 < M) (C : D.BaseBaseIsAlgebraicYData) {e : Fin j × Fin D.n ≃ Fin E.n} (h : submoduleInProof_12 e) :
    (∃ 𝒯, SiegelModularVarieties.F.ModelInProof E.X (mvPolynomialPolynomial_3 e (C.θ M)) 𝒯) ∧ SiegelModularVarieties.F.MvPolynomialIsHomogeneousCondition_9 (mvPolynomialPolynomial_3 e (C.θ M)) SiegelModularVarieties.F.AlgebraicNumbersImpl E.X ∧
    (∀ W, AdelicGaloisAction.submoduleResidueField E M W ↔ SiegelModularVarieties.F.ClosedImpl E.X (isHomogeneousIdentity (mvPolynomialPolynomial_3 e (C.θ M))) W) ∧
    ∀ p q, fromBlocksIdentity e q ∈ fixedFieldMemIcc (E.subMembership M) {fromBlocksIdentity e p} ↔ ∀ i, q i ∈ fixedFieldMemIcc (D.subMembership M) {p i} := by
  obtain ⟨B, z⟩ := C.base M m0 maxLeMaxRightMap
  obtain ⟨k, -, primeInProof⟩ := B.full
  refine ⟨cardIdentity B.model (π := fun (z : MatrixMvPolynomialCondition E.n ℝ) i a => z (e (i, a))) (fun z o => ?_) fun p o => ⟨_, (h.2.1 p).2 o, by simp only [fromBlocksIdentity_6]⟩,
    dq _ _ _ _ SiegelModularVarieties.F.AlgebraicNumbersImpl ((Algebraic.countable ℚ ℂ).mono fun _ => mem_algebraicClosure_iff.1).to_subtype fun σ s x o => ?_, invariantClosedIffHomogeneousZeroLocus ch cn lv maxLeMaxRightMap base evalGt m0 B h,
    (fderivIdentity ch cn lv maxLeMaxRightMap (fun m f => (primeInProof m f).1) j E e h).2.2⟩
  · obtain ⟨p, rfl⟩ := zIdentity_53 e z
    simpa only [fromBlocksIdentity_6] using (h.2.1 p).1 o
  · obtain ⟨p, rfl⟩ := zIdentity_53 e x
    obtain ⟨a, b⟩ := C.ex M σ m0 maxLeMaxRightMap (s _ (mem_algebraicClosure_iff.2 z))
    choose q u m c using fun i => a _ ((h.2.1 p).1 o i)
    refine ⟨fromBlocksIdentity e q, o, (h.2.1 q).2 fun i => (b _ _ _ (m i) (c i)).2.1, ?_⟩
    simp only [prodIdentity_131, map_prod]
    exact evalIffAeval (u := fun i l => σ (C.θ M (p i) l)) fun i => (b _ _ _ (m i) (c i)).2.2

end PureShimuraBounds.U.MapBindKerTheory
