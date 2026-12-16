import P.PureShimuraBounds.ZariskiClosureBounds.IntermediateField
import P.PureShimuraBounds.ZariskiClosureBounds.Lift
import P.PureShimuraBounds.ZariskiClosureBounds.IterateAddApplyOfRealHom
import P.PureShimuraBounds.ZariskiClosureBounds.PriorityExample

set_option autoImplicit false
set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 200000
noncomputable section
namespace PureShimuraBounds.K.R
open MvPolynomial Matrix Function AckLeAckLtAckRightTheory P
abbrev AlgebraicNumbersImpl := algebraicClosure ℚ ℂ
variable {R n i j k : ℕ} {α β γ σ τ : Type} [LstSubgroupCondition ℂ α] [LstSubgroupCondition ℂ β] [LstSubgroupCondition ℂ γ]
instance {b : ContainsSpecialLinearImpl R} : FInProof intermediateFieldInProof_2 (sAImpl b) := primePadicAlgCl_2.intermediateFieldInProof_11.sAImpl b
theorem submoduleSubfield (i j R : ℕ) : A i (A j R) = A (j + i) R := add_comm i j ▸ (iterate_add_apply _ i j R).symm
theorem nBound_7 (j : ℕ) (h : n ≤ R) : n ≤ A j R := h.trans (id_le_iterate_of_id_le (fun x => (lt_ack_right 6 x).le) j R)
theorem monotoneIterateOfIdLeLtAckRight_2 (h : i ≤ j := by omega) : A i R ≤ A j R := monotone_iterate_of_id_le (fun x => (lt_ack_right 6 x).le) h R
instance instMulIdentity_4 {b : ContainsSpecialLinearImpl R} [h : mulIdentity (sAImpl b) n j] : mulIdentity (sAImpl b) (A k n) (j + k) := ⟨((ack_mono_right 6).iterate k h.le).trans_eq (submoduleSubfield k j R)⟩
theorem instMulIdentityMax [Fintype σ] (h : Fintype.card σ ≤ n) : contDiffAtEqFderiv ℂ (σ → ℂ) ≤ n := ((Fintype.card_prod σ Unit).trans (mul_one _)).trans_le h
instance : Countable AlgebraicNumbersImpl := (Algebraic.countable ℚ ℂ).mono fun _ h => mem_algebraicClosure_iff.1 h
theorem zMemAlgebraicNumbers {z : ℂ} (h : IsAlgebraicSubringCondition n z) : z ∈ AlgebraicNumbersImpl :=
  let ⟨P, a, _, _, e⟩ := h; mem_algebraicClosure_iff.2 ((IsFractionRing.isAlgebraic_iff ℤ ℚ ℂ).1 ⟨P, a, e⟩)
theorem matrixIff_4 {Q : MvPolynomial σ AlgebraicNumbersImpl} : matrixInProof_9 n (map (algebraMap AlgebraicNumbersImpl ℂ) Q) ↔ matrixInProof_9 n Q :=
  and_congr (by rw [totalDegree, support_map_of_injective _ (algebraMap AlgebraicNumbersImpl ℂ).injective]; rfl)
    (forall_congr' fun m => by rw [coeff_map]; exact ⟨memLiftsLiftsIffCoeffLifts _, algebraMapIff_2 _⟩)
theorem lift {P : MvPolynomial σ ℂ} (h : matrixInProof_9 n P) : ∃ Q : MvPolynomial σ AlgebraicNumbersImpl, matrixInProof_9 n Q ∧ map (algebraMap AlgebraicNumbersImpl ℂ) Q = P := by
  obtain ⟨Q, rfl⟩ := mem_range_map_iff_coeffs_subset (f := algebraMap AlgebraicNumbersImpl ℂ).2 fun x (m : x ∈ P.coeffs) =>
    let ⟨ν, _, e⟩ := mem_coeffs_iff.1 m; ⟨⟨_, zMemAlgebraicNumbers (h.2 ν)⟩, e.symm⟩
  exact ⟨Q, matrixIff_4.1 h, rfl⟩
theorem matrixRename {K : Type} [CommRing K] {P : MvPolynomial σ K} {f : σ → τ} (e : Injective f) (h : matrixInProof_9 n P) : matrixInProof_9 n (rename f P) :=
  ⟨(totalDegree_rename_le f P).trans h.1, fun m => by
    by_cases z : (rename f P).coeff m = 0
    · exact z ▸ subringCard (oneLeR (h.2 0))
    · obtain ⟨u, rfl, -⟩ := coeff_rename_ne_zero f P m z
      exact coeff_rename_mapDomain f e P u ▸ h.2 u⟩
theorem impMatrix_2 {a : α} {c : β} (h : SubmoduleMatrixCondition ℂ n a c) (l : n ≤ R) : SubmoduleMatrixCondition ℂ R a c := fun x => (h x).imp fun _ q => ⟨matrixInProof_46 q.1 l, q.2⟩
theorem logLeFinrank (a : α) : {c : β | SubmoduleMatrixCondition ℂ n a c}.Countable := by
  have u : ∀ P : MvPolynomial (LstSubgroupCondition.ι ℂ (α × ℂ)) ℂ, ∃ p : Polynomial ℂ, ∀ t, p.eval t = ev (a, t) P := fun P => by
    induction P using MvPolynomial.induction_on with
    | C c => exact ⟨.C c, fun t => Polynomial.eval_C.trans (eval_C c).symm⟩
    | add p q x y => exact x.elim fun x e => y.elim fun y e' => ⟨x + y, fun t => by rw [Polynomial.eval_add, e, e']; exact (map_add _ _ _).symm⟩
    | mul_X p l x => exact x.elim fun x e => ⟨x * Sum.elim (fun l => .C (LstSubgroupCondition.e a l)) (fun _ => .X) l, fun t => by
        rw [Polynomial.eval_mul, e, ev, ev, map_mul, eval_X]
        exact congrArg _ (l.rec (fun _ => Polynomial.eval_C) fun _ => Polynomial.eval_X)⟩
  choose p e using u
  have : Countable (MvPolynomial (LstSubgroupCondition.ι ℂ (α × ℂ)) AlgebraicNumbersImpl) := Cardinal.mk_le_aleph0_iff.1 (cardinalMk_le_max.trans
    (max_le (max_le Cardinal.mk_le_aleph0 Cardinal.mk_le_aleph0) le_rfl))
  refine ((Set.countable_univ_pi fun _ => Set.countable_iUnion fun Q => ((p (map (algebraMap AlgebraicNumbersImpl ℂ) Q)).rootSet_finite ℂ).countable).preimage
    (LstSubgroupCondition.e (K := ℂ) (α := β)).injective).mono fun c h => Set.mem_univ_pi.2 fun x => ?_
  obtain ⟨P, s, z, t, o⟩ := h x
  obtain ⟨Q, -, rfl⟩ := lift s
  exact Set.mem_iUnion.2 ⟨Q, Polynomial.mem_rootSet.2 ⟨fun q => o (by rw [← e, q, Polynomial.eval_zero]), (Polynomial.eval₂_id.trans (e _ _)).trans z⟩⟩
def subsemiringMvPolynomial (n : ℕ) {B : Type} [CommRing B] [Algebra AlgebraicNumbersImpl B] (a : σ → B) (c : B) : Prop := ∃ p : Polynomial (MvPolynomial σ AlgebraicNumbersImpl), p.natDegree ≤ n ∧
  (∀ i, matrixInProof_9 n (p.coeff i)) ∧ p.eval₂ (aeval a : _ →ₐ[AlgebraicNumbersImpl] B) c = 0 ∧ p.map (aeval a : _ →ₐ[AlgebraicNumbersImpl] B).toRingHom ≠ 0
variable [Fintype σ] [Fintype τ]
theorem aevalGt_3 {P : MvPolynomial σ AlgebraicNumbersImpl} (h : matrixInProof_9 n P) : addSubmonoidInProof ℂ n fun w : σ → ℂ => aeval w P := fun _ =>
  ⟨rename (·, ()) (map (algebraMap AlgebraicNumbersImpl ℂ) P), matrixRename (fun _ _ => congrArg Prod.fst) (matrixIff_4.2 h), fun w =>
    by rw [ev, eval_rename, eval_map]; rfl⟩
variable (b : ContainsSpecialLinearImpl R)
include b
theorem bAImpl (j : ℕ) : ContainsSpecialLinearImpl (A j R) := nBound_7 j b
theorem evalGt_20 (s : Fintype.card σ ≤ R) {p : Polynomial (MvPolynomial σ AlgebraicNumbersImpl)} (d : p.natDegree ≤ R) (h : ∀ i, matrixInProof_9 R (p.coeff i)) :
    addSubmonoidInProof ℂ (A 6 R) fun w : (σ → ℂ) × ℂ => p.eval₂ (aeval w.1 : _ →ₐ[AlgebraicNumbersImpl] ℂ) w.2 := by
  have : mulIdentity (sAImpl b) _ 0 := ⟨s⟩
  have : mulIdentity (sAImpl b) _ 0 := ⟨d⟩
  have := fun l => (valuationSubringInProof.subringLinearMap (s := sAImpl b) (aevalGt_3 (h l))).comp
  simp only [Polynomial.eval₂_eq_sum_range, Finset.sum_range, RingHom.coe_coe]
  exact natDegreeNeEval_2 (sAImpl b) 6
variable (p : contDiffAtEqFderiv ℂ α ≤ R) (q : contDiffAtEqFderiv ℂ β ≤ R)
include p q
theorem mulIdentityMvPolynomialGt : ElimCardValuationSubringCondition (A 9 R) fun x : α × β => SubmoduleMatrixCondition ℂ R x.1 x.2 := by
  have : mulIdentity (sAImpl b) _ 0 := ⟨p⟩
  have : mulIdentity (sAImpl b) _ 0 := ⟨q⟩
  have := fun P : {P : MvPolynomial (LstSubgroupCondition.ι ℂ (α × ℂ)) ℂ // matrixInProof_9 R P} => (valuationSubringInProof.subringLinearMap (s := sAImpl b) (show addSubmonoidInProof ℂ R fun x : α × ℂ => ev x P.1 from fun _ => ⟨_, P.2, fun _ => rfl⟩)).comp₂
    (g := fun (a : α) (t : ℂ) => ev (a, t) P.1)
  have := fun l => (valuationSubringInProof.subringLinearMap (s := sAImpl b) (co (addSubmonoidGtA (K := ℂ) (α := β) (starIdentity b)) l)).comp
  have : ElimCardValuationSubringCondition (A 9 R) fun x : α × β => ∀ l, ∃ P : {P : MvPolynomial (LstSubgroupCondition.ι ℂ (α × ℂ)) ℂ // matrixInProof_9 R P}, ev (x.1, LstSubgroupCondition.e (K := ℂ) x.2 l) P.1 = 0 ∧ ∃ t : ℂ, ¬ ev (x.1, t) P.1 = 0 :=
    aMembership_2 (sAImpl b) 9
  simpa only [Subtype.exists, exists_prop, SubmoduleMatrixCondition, ne_eq] using this
theorem elimBound {S : α × β → Prop} (h : ElimCardValuationSubringCondition (A j R) S) {a c} (m : S (a, c)) : (∃ c', S (a, c') ∧ SubmoduleMatrixCondition ℂ (A (j + 2) R) a c') ∧
    ({c' | S (a, c')}.Countable → SubmoduleMatrixCondition ℂ (A (j + 2) R) a c ∧ {c' | S (a, c')}.ncard ≤ A (j + 2) R) :=
  submoduleSubfield 2 j R ▸ primePadicAlgCl_2.intermediateFieldInProof_10 α β _ (bAImpl b j) (nBound_7 j p) (nBound_7 j q) _ h () a c m
theorem matrixIdentity_394 {a : α} {c : β} (h : MvPolynomialMatrixCondition ℂ (A j R) a) (r : SubmoduleMatrixCondition ℂ (A j R) a c) : MvPolynomialMatrixCondition ℂ (A (j + 1) R) c :=
  submoduleSubfield 1 j R ▸ OptMemAlgebraicClosureIffTheory.algebraicIndependentAlgebraic_2.1 α β _ (bAImpl b j) (nBound_7 j p) (nBound_7 j q) a c h r
omit p in
theorem ncardBound_2 {S : β → Prop} (h : ElimCardValuationSubringCondition (A j R) S) {c} (m : S c) : (∃ c', S c' ∧ MvPolynomialMatrixCondition ℂ (A (j + 5) R) c') ∧
    ({c' | S c'}.Countable → MvPolynomialMatrixCondition ℂ (A (j + 5) R) c) := by
  have : mulIdentity (sAImpl b) _ 0 := ⟨q⟩
  have u : contDiffAtEqFderiv ℂ Unit ≤ R := subgroupEquivEval (sAImpl b) _ 0
  have := (logDet.subringLinearMap (s := sAImpl b) h).comp
  have := elimBound b u q (j := j + 2) (S := fun x : Unit × β => S x.2) (aMembership_2 (sAImpl b) _) (a := ()) m
  exact ⟨this.1.imp fun _ r => ⟨r.1, matrixIdentity_394 b u q nofun r.2⟩, fun r => matrixIdentity_394 b u q nofun (this.2 r).1⟩
variable (r : contDiffAtEqFderiv ℂ γ ≤ R) {a : α} {c : β} {d : γ}
include r
theorem mulIdentityLogDet {S : (α × β) × γ → Prop} (h : ElimCardValuationSubringCondition (A 12 R) S) (u : SubmoduleMatrixCondition ℂ R a c) (m : S ((a, c), d)) (f : ∀ c', {d' | S ((a, c'), d')}.Countable) :
    SubmoduleMatrixCondition ℂ (A 18 R) a d := by
  have : mulIdentity (sAImpl b) _ 0 := ⟨p⟩
  have : mulIdentity (sAImpl b) _ 0 := ⟨q⟩
  have : mulIdentity (sAImpl b) _ 0 := ⟨r⟩
  have := (logDet.subringLinearMap (s := sAImpl b) h).comp _ (fun x : (α × γ) × β => ((x.1.1, x.2), x.1.2)) _ (h' := .mk' (h := .mk'))
  have := (logDet.subringLinearMap (s := sAImpl b) (mulIdentityMvPolynomialGt b p q)).comp₂ (S := fun _ (a : α) (c : β) => SubmoduleMatrixCondition ℂ R a c)
  exact ((elimBound b p r (j := 16) (S := fun x => ∃ c' : β, SubmoduleMatrixCondition ℂ R x.1 c' ∧ S ((x.1, c'), x.2)) (aMembership_2 (sAImpl b) 16) ⟨c, u, m⟩).2
    (((logLeFinrank a).biUnion fun c' _ => f c').mono fun _ ⟨c', x, y⟩ => Set.mem_biUnion x y)).1
theorem mulIdentityNBound (u : SubmoduleMatrixCondition ℂ R a c) (v : SubmoduleMatrixCondition ℂ R (a, c) d) : SubmoduleMatrixCondition ℂ (A 18 R) a d :=
  have : mulIdentity (sAImpl b) _ 0 := ⟨p⟩
  have : mulIdentity (sAImpl b) _ 0 := ⟨q⟩
  mulIdentityLogDet b p q r (eqvAddSubmonoid (mulIdentityMvPolynomialGt (bAImpl b 1) (subgroupEquivEval (sAImpl b) _ 1) (nBound_7 1 r)) ((submoduleSubfield 9 1 R).trans_le monotoneIterateOfIdLeLtAckRight_2)) u (impMatrix_2 v (nBound_7 1 le_rfl)) fun _ => logLeFinrank _
theorem aevalIdentity_145 {f : α × β → γ} (h : addSubmonoidInProof ℂ (A 8 R) f) (u : SubmoduleMatrixCondition ℂ R a c) : SubmoduleMatrixCondition ℂ (A 18 R) a (f (a, c)) := by
  have : mulIdentity (sAImpl b) _ 0 := ⟨p⟩
  have : mulIdentity (sAImpl b) _ 0 := ⟨q⟩
  have : mulIdentity (sAImpl b) _ 0 := ⟨r⟩
  have := (valuationSubringInProof.subringLinearMap (s := sAImpl b) h).comp
  exact mulIdentityLogDet b p q r (S := fun x => x.2 = f x.1) (aMembership_2 (sAImpl b) 12) u rfl fun c => Set.countable_singleton (f (a, c))
omit p q r
variable (s : Fintype.card σ ≤ R)
include s
theorem mulIdentityValuationSubring {a : σ → ℂ} {c : ℂ} (h : subsemiringMvPolynomial R a c) : SubmoduleMatrixCondition ℂ (A 11 R) a c := by
  obtain ⟨p, d, q, e, o⟩ := h
  have : mulIdentity (sAImpl b) _ 0 := ⟨s⟩
  have := valuationSubringInProof.subringLinearMap (s := sAImpl b) (evalGt_20 b s d q)
  exact ((elimBound b (instMulIdentityMax s) (subgroupEquivEval (sAImpl b) _ 0) (j := 9) (S := fun w => p.eval₂ (aeval w.1 : _ →ₐ[AlgebraicNumbersImpl] ℂ) w.2 = 0) (aMembership_2 (sAImpl b) _) e).2
    ((Polynomial.finite_setOf_isRoot o).countable.mono fun t z => (Polynomial.eval₂_eq_eval_map _).symm.trans z)).1

end PureShimuraBounds.K.R
