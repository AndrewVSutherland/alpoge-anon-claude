import P.IntegralShimuraModels.HeckeFrobenius.GalSmulLeRight

set_option autoImplicit false
noncomputable section
namespace PureShimura.SubmoduleMatrixCondition_3
open NumberField IsDedekindDomain HeightOneSpectrum WithZero Module
open scoped Classical
variable {L K : Type} [Field L] [NumberField L] [Field K] [NumberField K] [Algebra L K] [IsGalois L K] {R : Set (valuationSubringInProof L)} {l : ℕ}

theorem xMemW {M : Type} [AddGroup M] {H : AddSubgroup M} {a b : M} (e : a = b) (m : b ∈ H) : a ∈ H := e ▸ m
variable (L) in
def frameInProof (w : valuationSubringInProof K) : Prop := ∀ g : Gal(K/L), submoduleInProof_2 g w = w → g = 1
theorem logLeFinrank {w v : valuationSubringInProof K} (h : frameInProof L v) (e : totalDegreeIffEval L w = totalDegreeIffEval L v) : (∑ g : Gal(K/L), if submoduleInProof_2 g w = v then (1 : ℤ) else 0) = 1 := by
  obtain ⟨g, rfl⟩ := injectivePolynomial e.symm
  refine (Finset.sum_eq_single g⁻¹ (fun a _ n => if_neg fun z => n (eq_inv_of_mul_eq_one_right (h (g * a) z))) (by simp)).trans (if_pos ?_)
  exact congrArg (submoduleInProof_2 · v) (mul_inv_cancel g)
theorem frameInProof.algebraMapInProof_10 {w : valuationSubringInProof K} (h : frameInProof L w) : PrimeAlgebraicNumbersCondition (algebraMap L K) w := (ringHomBound (L := L) w).elim fun _ e => SubmoduleMatrixCondition_3.algebraMapInProof_10 ((e w rfl).trans (logLeFinrank h rfl))
omit [NumberField L] [NumberField K] [IsGalois L K] in
theorem all [FiniteDimensional L K] {σ : Gal(K/L)} (s : ∀ g, g ∈ Subgroup.zpowers σ) {P : Gal(K/L) → Prop} (a : P 1)
    (b : ∀ g, P g → P (σ * g)) (g : Gal(K/L)) : P g := by
  obtain ⟨n, rfl⟩ := mem_powers_iff_mem_zpowers.2 (s g)
  induction n with
  | zero => exact a
  | succ n ih => exact (congrArg P (pow_succ' σ n)).mpr (b _ ih)

def submoduleInProof_44 (R S : Set (valuationSubringInProof L)) (Y T : AddSubgroup (subalgebraInProof_8 L)) : AddSubgroup (Dv L) where
  carrier := {d | ∃ z ∈ Y, ∃ x ∈ T, ∀ v ∉ R, d v = valuationIdentity v z + if v ∈ S then 0 else valuationIdentity v x}
  zero_mem' := ⟨0, zero_mem _, 0, zero_mem _, by simp⟩
  add_mem' := fun ⟨z, a, x, b, e⟩ ⟨z', a', x', b', e'⟩ => ⟨z + z', add_mem a a', x + x', add_mem b b', fun v m => by
    rw [Finsupp.add_apply, e v m, e' v m, map_add, map_add]; split_ifs <;> ring⟩
  neg_mem' := fun ⟨z, a, x, b, e⟩ => ⟨-z, neg_mem a, -x, neg_mem b, fun v m => by
    rw [Finsupp.neg_apply, e v m, map_neg, map_neg]; split_ifs <;> ring⟩

theorem singleMembership [IsTotallyComplex L] (p : l.Prime) (d : finrank L K = l) (f : R.Finite) (r : ∀ w : valuationSubringInProof K, totalDegreeIffEval L w ∉ R → PrimeAlgebraicNumbersCondition (algebraMap L K) w) :
    ∃ (k : ℕ) (H : AddSubgroup (Dv L)), (∀ z ∈ V R k, natDegreeBound z ∈ H) ∧ (∀ v, l • .single v 1 ∈ H) ∧ (∀ v ∈ R, .single v 1 ∈ H) ∧
      (∀ w : valuationSubringInProof K, frameInProof L w → .single (totalDegreeIffEval L w) 1 ∈ H) ∧ ∃ v, .single v 1 ∉ H := by
  have := Fact.mk p
  have c := (IsGalois.card_aut_eq_finrank L K).trans d
  have subIffAsIdeal := isCyclic_of_prime_card c
  obtain ⟨σ, s⟩ := subIffAsIdeal.exists_generator
  obtain ⟨W, k, w1Impl, w2Impl, submoduleExpSym, submoduleInProof_20⟩ := detLog K f
  obtain ⟨A, a1, a2⟩ := toAddSubgroupAddMonoidHom L
  obtain ⟨B, b1Impl, b2Impl⟩ := toAddSubgroupAddMonoidHom K
  obtain ⟨S, s1, s2, s3Impl, s4Impl⟩ : ∃ S : Set (valuationSubringInProof L), S.Finite ∧ R ⊆ S ∧ A ⊆ S ∧ B ⊆ totalDegreeIffEval L ⁻¹' S := ⟨R ∪ A ∪ totalDegreeIffEval L '' B,
    (f.union a1).union (b1Impl.image _), fun _ m => .inl (.inl m), fun _ m => .inl (.inr m), fun w m => .inr ⟨w, m, rfl⟩⟩
  have submoduleMatrix_6 := finrankBoundIdentity_13 (algebraMap L K) s1
  let T : AddSubgroup (subalgebraInProof_8 L) := U Sᶜ ⊔ (dNotMemAdjoin (K := K) L).range ⊔ (W ⊓ U (totalDegreeIffEval L ⁻¹' S)).comap (up K)
  let H := submoduleInProof_44 R S ((V (totalDegreeIffEval L ⁻¹' R) k).comap (up K)) T
  have n : ∀ (v : valuationSubringInProof K) (n : ℤ), (∀ w, totalDegreeIffEval L w = totalDegreeIffEval L v → (∑ g : Gal(K/L), if submoduleInProof_2 g w = v then 1 else 0) = n) →
      Finsupp.single (totalDegreeIffEval L v) n ∈ H := fun v n h => by
    obtain ⟨y, e⟩ := xMembership_10 submoduleMatrix_6 (fun w => if totalDegreeIffEval L w ∈ R then 0 else Finsupp.single v 1 w) k
    obtain ⟨π, q⟩ := b2Impl (.single v 1)
    refine ⟨dNotMemAdjoin L y, by rw [AddSubgroup.mem_comap, galIdentity]; exact sum_mem fun g _ => submoduleSubmoduleIdentityMem g fun w m => (e w (s2 m)).2 (if_pos m) w rfl, dNotMemAdjoin L (π - y),
      AddSubgroup.mem_sup_left (AddSubgroup.mem_sup_right ⟨_, rfl⟩), fun t m => ?_⟩
    obtain ⟨w, rfl⟩ := finrankBoundEqV (algebraMap L K) t
    have : Finsupp.single (totalDegreeIffEval L v) n (totalDegreeIffEval L w) = ∑ g : Gal(K/L), Finsupp.single v (1 : ℤ) (submoduleInProof_2 g w) := by
      by_cases z : totalDegreeIffEval L w = totalDegreeIffEval L v
      · rw [z, Finsupp.single_eq_same, ← h w z]
        exact Finset.sum_congr rfl fun g _ => by rw [Finsupp.single_apply]; exact if_congr eq_comm rfl rfl
      · rw [Finsupp.single_eq_of_ne z]
        exact (Finset.sum_eq_zero fun g _ => Finsupp.single_eq_of_ne fun q : submoduleInProof_2 g w = v => z (q ▸ (submoduleIdentity_161 w g).symm)).symm
    rw [this, ← (r w m).2, ← (r w m).2]
    split_ifs with z
    · rw [add_zero, valuationIdentityEqGal]
      exact Finset.sum_congr rfl fun g _ => ((e _ (show totalDegreeIffEval L (submoduleInProof_2 g w) ∈ S from (submoduleIdentity_161 w g).symm ▸ z)).1.trans
        (if_neg (by rwa [submoduleIdentity_161]))).symm
    · rw [← map_add, ← map_add, ← map_add, add_sub_cancel, valuationIdentityEqGal]
      exact Finset.sum_congr rfl fun g _ => (q _ fun t => z (Set.mem_of_eq_of_mem (submoduleIdentity_161 w g).symm (s4Impl t))).symm
  have n1 := fun w (h : frameInProof L w) => n w 1 fun _ => logLeFinrank h
  refine ⟨k, H, fun z m => ⟨z, idealIdentityMemFinrankBound _ m, 0, zero_mem _, fun v _ => by simp [valuationIdentityIdentity_18]⟩, fun v => ?_, fun v m =>
    ⟨0, zero_mem _, 0, zero_mem _, fun t q => by simp [Finsupp.single_eq_of_ne (ne_of_mem_of_not_mem m q).symm]⟩, n1,
    not_forall.1 fun top => ?_⟩
  · obtain ⟨w, rfl⟩ := finrankBoundEqV (algebraMap L K) v
    by_cases h : frameInProof L w
    · exact nsmul_mem (n1 w h) l
    obtain ⟨g, e⟩ := not_forall.1 h
    have x := all (fun _ => mem_zpowers_of_prime_card c (Classical.not_imp.1 e).2) (P := fun a => submoduleInProof_2 a w = w) (submoduleEqW w)
      fun a q => by rw [submoduleIdentity_6, (Classical.not_imp.1 e).1, q]
    rw [Finsupp.smul_single, nsmul_one]
    refine n w l fun t q => ?_
    obtain ⟨a, rfl⟩ := injectivePolynomial q.symm
    simp only [x, if_true, Finset.sum_const, Finset.card_univ, nsmul_one, ← Nat.card_eq_fintype_card, c]
  have evalEqSuccAbove : ∀ x, x ∈ T := fun x => by
    obtain ⟨z, a, y, b, e⟩ := gen (H := H) (d := (natDegreeBound x).filter (· ∉ S)) fun v _ => top v
    rw [show x = x - z - y + z + y by abel]
    refine add_mem (add_mem (AddSubgroup.mem_sup_left (AddSubgroup.mem_sup_left fun v m => ?_))
      (AddSubgroup.mem_sup_right ⟨w1Impl a, fun w m => (em (totalDegreeIffEval L w ∈ R)).elim (transLeExpBoundLe a w) fun q => (valuationIdentityIff_7 _ w z).2 ?_⟩)) b
    · have := e v fun q => m (s2 q)
      rw [Finsupp.filter_apply_pos (· ∉ S) _ m, if_neg (show v ∉ S from m), valuationIdentityIdentity_18] at this
      rw [map_sub, map_sub, this]; ring
    · have := e _ q
      rwa [Finsupp.filter_apply_neg (· ∉ S) _ (not_not.2 m), if_pos (show totalDegreeIffEval L w ∈ S from m), add_zero, eq_comm] at this
  let ρ := matrixZMod L K
  have fx : ∀ c : subalgebraInProof_8 L, (ρ σ - 1) (up K c) = 0 := fun c => sub_eq_zero.2 (xEqY_21 (σ.commutes _))
  have cyc : ∀ Y : AddSubgroup (subalgebraInProof_8 K), (∀ g : Gal(K/L), ∀ x ∈ Y, adjugateEqDet g x ∈ Y) → ∀ x, adjugateEqDet σ x - x ∈ Y → ∀ g : Gal(K/L), adjugateEqDet g x - x ∈ Y :=
    fun Y a x b => all s (xMemW (sub_self x) (zero_mem Y)) fun g q => xMemW
      (by rw [map_sub, sub_add_sub_cancel]; rfl) (add_mem (a σ _ q) b)
  have morSubalgebraEndGt : ∀ (Y : Set (valuationSubringInProof L)) x, adjugateEqDet σ x - x ∈ U (totalDegreeIffEval L ⁻¹' Y) → ∃ e : Dv L, ∀ w, totalDegreeIffEval L w ∈ Y → totalDegreeIffEval L w ∉ R → valuationIdentity w x = e (totalDegreeIffEval L w) :=
    fun Y x a => ⟨(natDegreeBound (dNotMemAdjoin L x)).mapRange (· / l) (Int.zero_ediv _), fun w m q => by
      rw [Finsupp.mapRange_apply, valuationIdentityIdentity_18, ← (r w q).2, galIdentity, map_sum, Finset.sum_congr rfl fun g _ => sub_eq_zero.1
        ((map_sub _ _ _).symm.trans (cyc _ (fun g _ => submoduleSubmoduleIdentityMem_2 g) x a g w m)), Finset.sum_const, Finset.card_univ,
        ← Nat.card_eq_fintype_card, c, nsmul_eq_mul, Int.mul_ediv_cancel_left _ (Int.natCast_ne_zero.2 p.ne_zero)]⟩
  have nN : ∀ y, (∑ g, ρ g) y = up K (dNotMemAdjoin L y) := fun y => (AddMonoidHom.finsetSum_apply _ _ _).trans (galIdentity y).symm
  have o := (orderOf_eq_card_of_forall_mem_zpowers s).trans c
  obtain ⟨e1, -, e2⟩ := finrankEqCard_3 submoduleMatrix_6
  have le : V (totalDegreeIffEval L ⁻¹' S) k ≤ W ⊓ U (totalDegreeIffEval L ⁻¹' S) := le_inf ((transLeExpLeExpLe (Set.preimage_mono s2) le_rfl).trans w1Impl) transLeExpBoundLe
  have H1 : U (totalDegreeIffEval L ⁻¹' S)ᶜ ⊓ (∑ g, ρ g).ker ≤ (U (totalDegreeIffEval L ⁻¹' S)ᶜ).map (ρ σ - 1 : AddMonoid.End (subalgebraInProof_8 K)) := fun x m => by
      have prodEqMul : (∑ g, ρ g) (-x) = 0 := by rw [map_neg, show (∑ g, ρ g) x = 0 from (AddSubgroup.mem_inf.1 m).2, neg_zero]
      rw [nN] at prodEqMul
      obtain ⟨y, q⟩ := groupCohomology.exists_div_of_norm_eq_one s (x := u (-x)) ((algebraMap L K).injective
        ((congrArg u prodEqMul).trans (map_one (algebraMap L K)).symm))
      obtain ⟨y, q⟩ : ∃ y : subalgebraInProof_8 K, adjugateEqDet σ y - y = x := ⟨.ofMul y, by
        rw [← neg_inj, neg_sub]; exact xEqY_21 ((subIdentity_70 (.ofMul y) (adjugateEqDet σ (.ofMul y))).trans q)⟩
      obtain ⟨e, t⟩ := morSubalgebraEndGt Sᶜ y (xMemW q (AddSubgroup.mem_inf.1 m).1)
      obtain ⟨z, j⟩ := a2 e
      exact ⟨y - up K z, fun w v => by
        rw [map_sub, (r w fun i => v (s2 i)).2, j _ fun i => v (s3Impl i), t w v fun i => v (s2 i), sub_self],
        show (ρ σ - 1) (y - up K z) = x by rw [map_sub, fx, sub_zero]; exact q⟩
  have H2 : ∀ x, (ρ σ - 1) x ∈ W ⊓ U (totalDegreeIffEval L ⁻¹' S) → ∃ e ∈ U (totalDegreeIffEval L ⁻¹' S)ᶜ ⊓ (ρ σ - 1).ker, ∃ y,
      x - e - (∑ g, ρ g) y ∈ W ⊓ U (totalDegreeIffEval L ⁻¹' S) := fun x m => by
      obtain ⟨z, q⟩ := submoduleExpSym x (cyc W w2Impl x m.1)
      obtain ⟨e, t⟩ := morSubalgebraEndGt S x m.2
      obtain ⟨y, j⟩ := xMembership_10 s1 (fun v => if v ∈ R then 0 else e v - valuationIdentity v z) k
      have fIff := idealIdentityMemFinrankBound (algebraMap L K) (show y ∈ V R k from fun v i => (j v (s2 i)).2 (if_pos i) v rfl)
      obtain ⟨_, i, z₃, i3Impl, i0⟩ := AddSubgroup.mem_sup.1 (evalEqSuccAbove (z + y))
      obtain ⟨z₁, i1Impl, _, ⟨z₂, rfl⟩, rfl⟩ := AddSubgroup.mem_sup.1 i
      refine ⟨up K z₁, ⟨fun w v => (valuationIdentityIff_7 _ w _).2 (i1Impl _ v), fx z₁⟩, z₂, ?_⟩
      rw [nN, sub_sub, ← map_add, eq_sub_of_add_eq i0, map_sub, map_add,
        show x - (up K z + up K y - up K z₃) = up K z₃ - (up K z - x + up K y) by abel]
      refine sub_mem (AddSubgroup.mem_comap.1 i3Impl) ⟨W.add_mem q (w1Impl fIff), fun w v => (em (totalDegreeIffEval L w ∈ R)).elim (submoduleInProof_20 (add_mem q (w1Impl fIff)) w) fun i => ?_⟩
      rw [map_add, map_sub, (r w i).2, (r w i).2, t w v i, (j _ v).1, if_neg i]
      ring
  have key : finrank ℤ ↥(U (totalDegreeIffEval L ⁻¹' S)ᶜ ⊓ (W ⊓ U (totalDegreeIffEval L ⁻¹' S))) ≤
      l * finrank ℤ ↥(U (totalDegreeIffEval L ⁻¹' S)ᶜ ⊓ (ρ σ - 1).ker ⊓ (W ⊓ U (totalDegreeIffEval L ⁻¹' S))) := aevalIdentity_28 p (D := ρ σ - 1) (N := ∑ g, ρ g) (E := U (totalDegreeIffEval L ⁻¹' S)ᶜ) (V := W ⊓ U (totalDegreeIffEval L ⁻¹' S)) (by
    rw [sub_add_cancel, ← IsCyclic.image_range_orderOf s, Finset.sum_image (by simpa using pow_injOn_Iio_orderOf), o]
    exact Finset.sum_congr rfl fun i _ => map_pow _ _ _) (by
    rw [mul_sub, mul_one, Finset.sum_mul, sub_eq_zero]
    exact Fintype.sum_equiv (Equiv.mulRight σ) _ _ fun _ => (map_mul ρ _ _).symm)
    (by rintro _ ⟨x, m, rfl⟩; exact AddSubgroup.sub_mem _ (submoduleSubmoduleIdentityMem_2 (R := Sᶜ) σ m) m)
    (fun x m => AddSubgroup.mem_inf.2 ⟨sub_mem (w2Impl σ x m.1) m.1, sub_mem (submoduleSubmoduleIdentityMem_2 σ m.2) m.2⟩) H1 H2
    fun z => (e2 k).1 (Nat.eq_zero_of_zero_dvd (z ▸ AddSubgroup.index_dvd_of_le (sup_le_sup_left le _)))
  obtain ⟨u1, primrecGtUnpair⟩ := univIsTotallyComplex L
  obtain ⟨f1, f2⟩ := kerRange (H := U .univ) (up (L := L) K)
  have := (finrankBound_27 (inf_le_left : U (totalDegreeIffEval L ⁻¹' S)ᶜ ⊓ (W ⊓ U (totalDegreeIffEval L ⁻¹' S)) ≤ _)).1
  have k1Impl := ((e2 k).2.ge.trans (finrankBound_27 (inf_le_inf_left _ le)).2).trans (key.trans (Nat.mul_le_mul_left l ((finrankBound_27 (K := (U .univ).map (up K))
    fun x m => by
      obtain ⟨z, q⟩ := (IsGalois.mem_range_algebraMap_iff_fixed (F := L) (u x)).2 fun g => congrArg u (sub_eq_zero.1
        (cyc ⊥ (fun g x q => (congrArg _ q).trans (map_zero _)) x m.1.2 g))
      obtain ⟨y, rfl⟩ : ∃ y : subalgebraInProof_8 L, up K y = x := ⟨mk z fun i => valueNeZero_17 x (by rw [← q, i, map_zero]), xEqY_21 q⟩
      refine ⟨y, fun v _ => ?_, rfl⟩
      obtain ⟨w, rfl⟩ := finrankBoundEqV (algebraMap L K) v
      exact (valuationIdentityIff_7 _ w _).1 ((em _).elim (m.2.2 w) (m.1.1 w))).2.trans (Nat.le.intro f2))))
  have k2Impl := (univIsTotallyComplex K).2 (isTotallyComplex_of_algebra L K)
  rw [← finrank_mul_finrank ℚ L K, d, ← primrecGtUnpair ‹_›] at k2Impl
  nlinarith [p.two_le]

omit [IsGalois L K]
variable (l) in
abbrev subringInProof_54 : AddSubgroup (subalgebraInProof_8 L) := (nsmulAddMonoidHom l).range
variable (l) in
def submoduleAddSubmonoid (a : subalgebraInProof_8 L) (v : valuationSubringInProof L) : Prop := ∃ c, polynomialMvPolynomial_3 v (u (a - l • c) - 1) < polynomialMvPolynomial_3 v l ^ l
theorem singleMembership_5 [IsTotallyComplex L] (p : l.Prime) {ζ : L} (z : IsPrimitiveRoot ζ l) {a : subalgebraInProof_8 L} (n : a ∉ subringInProof_54 l) (f : R.Finite)
    (r : ∀ v ∉ R, submoduleAddSubmonoid l a v ∨ polynomialMvPolynomial_3 v l = 1 ∧ valuationIdentity v a = 0) : ∃ (k : ℕ) (H : AddSubgroup (Dv L)), V R k ⊔ subringInProof_54 l ≤ H.comap natDegreeBound ∧
      (∀ d, l • d ∈ H) ∧ (∀ v, v ∈ R ∨ submoduleAddSubmonoid l a v → .single v 1 ∈ H) ∧ ∃ v, .single v 1 ∉ H := by
  have n' : ∀ b, b ^ l ≠ u a := fun b e => n ⟨mk b fun i => valueNeZero_17 a (by rw [← e, i, zero_pow p.ne_zero]), xEqY_21 ((powIdentity_52 _ _).trans e)⟩
  have i := X_pow_sub_C_irreducible_of_prime p n'
  have z' : (primitiveRoots l L).Nonempty := ⟨ζ, (mem_primitiveRoots p.pos).2 z⟩
  have := Fact.mk p
  obtain ⟨K, _, _, _, _, d, α, e⟩ : ∃ (K : Type) (_ : Field K) (_ : NumberField K) (_ : Algebra L K) (_ : IsGalois L K), finrank L K = l ∧
      ∃ α : K, α ^ l = algebraMap L K (u a) := ⟨(Polynomial.X ^ l - Polynomial.C (u a)).SplittingField, _, .of_module_finite L _, _,
    isGalois_of_isSplittingField_X_pow_sub_C z' i _, finrank_of_isSplittingField_X_pow_sub_C z' i _, _, rootOfSplitsXPowSubC_pow _ _⟩
  have c := (IsGalois.card_aut_eq_finrank L K).trans d
  have α0 : α ≠ 0 := fun q => valueNeZero_17 (up K a) (e.symm.trans (by rw [q, zero_pow p.ne_zero]))
  have η : ∀ g : Gal(K/L), (α / g α) ^ l = 1 ∧ (g ≠ 1 → α / g α ≠ 1) := fun g => ⟨by
    rw [div_pow, ← map_pow, e, g.commutes, div_self ((map_ne_zero _).2 (valueNeZero_17 a))], fun q t => by
    obtain ⟨b, rfl⟩ := (IsGalois.mem_range_algebraMap_iff_fixed (F := L) α).2 (all (fun _ => mem_zpowers_of_prime_card c q) rfl
      fun h j => (congrArg g j).trans (eq_of_div_eq_one t).symm)
    exact n' b ((algebraMap L K).injective ((map_pow _ _ _).trans e))⟩
  have sp : ∀ w : valuationSubringInProof K, submoduleAddSubmonoid l a (totalDegreeIffEval L w) → frameInProof L w := fun w ⟨b, q⟩ g t => by_contra fun j => by
    obtain ⟨m, m0, h, -⟩ := eNeFinrankBound (algebraMap L K) w
    have q := pow_lt_pow_left₀ q zero_le' m0
    rw [← map_pow _ _ l, ← h, ← h, map_sub, map_one, subIdentity_70, map_div₀, ← e, powIdentity_52, map_pow, ← div_pow, map_pow, map_natCast, map_pow] at q
    obtain ⟨i, -, x, -⟩ := rtImpl _ (z.map_of_injective (algebraMap L K).injective) p.pos q
    have inrLeValuation : ∀ y, polynomialMvPolynomial_3 w (g y) = polynomialMvPolynomial_3 w y := fun y => ((xMembershipFiniteSingletonMap w g).1 y).trans (congrArg (polynomialMvPolynomial_3 · y) t)
    have y := Valuation.map_sub_lt _ x ((inrLeValuation _).trans_lt x)
    rw [map_sub g, map_pow g, g.commutes, sub_sub_sub_cancel_right, show ∀ s : L, α / algebraMap L K s - g (α / algebraMap L K s) =
      (α / g α - 1) * g (α / algebraMap L K s) from fun s => by
        rw [map_div₀, g.commutes, sub_mul, one_mul, div_mul_div_cancel₀ ((map_ne_zero g).2 α0)], map_mul, inrLeValuation,
      oneIdentity_26 _ p.ne_zero (valuationEqOne_9 _ (q.trans_le (pow_le_one' (submoduleLeOne_2 _ l) l))), mul_one] at y
    exact y.not_ge (evalIff_4 _ p.ne_zero (η g).1 ((η g).2 j))
  obtain ⟨k, H, h1, h2, h3, h4, h5⟩ := singleMembership p d f fun w m => (em (frameInProof L w)).elim frameInProof.algebraMapInProof_10 fun q => by
    obtain ⟨r1, r2⟩ := (r _ m).resolve_left fun j => q (sp w j)
    obtain ⟨g, t⟩ := not_forall.1 q
    have inrLeValuation : ∀ (h : Gal(K/L)) y, polynomialMvPolynomial_3 w (h y) = polynomialMvPolynomial_3 w y := all (fun _ => mem_zpowers_of_prime_card c (Classical.not_imp.1 t).2)
      (fun _ => rfl) fun h j y => (((xMembershipFiniteSingletonMap w g).1 _).trans (congrArg (polynomialMvPolynomial_3 · _) (Classical.not_imp.1 t).1)).trans (j y)
    have v1 := oneIdentity_26 (polynomialMvPolynomial_3 w) p.ne_zero ((congrArg _ e).trans (mvPolynomialDistinct_4.1 ((valuationIdentityIff_7 _ w a).2 r2)))
    obtain ⟨π, o⟩ := xMembership_10 (Set.finite_singleton w) 1 0
    obtain ⟨j, o'⟩ : ∃ j, ¬ polynomialMvPolynomial_3 w (algebraMap L K (Algebra.trace L K (u π / α ^ j))) < polynomialMvPolynomial_3 w (u π) := not_forall.1 fun x => by
      have := (polynomialMvPolynomial_3 w).map_sum_lt (s := Finset.range l) (f := fun j => algebraMap L K (Algebra.trace L K (u π / α ^ j)) * α ^ j)
        (valueNeZero_50 (valueNeZero_17 π)) fun j _ => by rw [map_mul, map_pow, v1, one_pow, mul_one]; exact x j
      simp only [trace_eq_sum_automorphisms, Finset.sum_mul, map_div₀, map_pow, div_mul_eq_mul_div, mul_div_assoc, ← div_pow] at this
      rw [Finset.sum_comm, Finset.sum_eq_single 1 (fun h _ y => by
        rw [← Finset.mul_sum, (mul_eq_zero.1 ((geom_sum_mul _ l).trans (sub_eq_zero.2 (η h).1))).resolve_right
          (sub_ne_zero.2 ((η h).2 y)), mul_zero]) (by simp)] at this
      obtain ⟨m, -, h, -⟩ := eNeFinrankBound (algebraMap L K) w
      have := (congrArg _ (map_natCast _ l).symm).trans ((h l).trans ((congrArg (· ^ m) r1).trans (one_pow m)))
      simp_all
    have powBoundInProof := (not_lt.1 o').antisymm (by
      rw [trace_eq_sum_automorphisms]
      exact Valuation.map_sum_le _ fun h _ => by rw [inrLeValuation, map_div₀, map_pow, v1, one_pow, div_one])
    exact algebraMapInProof_10 (x := mk _ fun y => valueNeZero_50 (valueNeZero_17 π) (powBoundInProof.trans (by rw [y, map_zero, map_zero]))) (valuationIdentityEqToFinset.2 (powBoundInProof.symm.trans (valuationIdentityEqToFinset.1 (o w rfl).1)))
  have h6Impl := fun d => gen (H := H.comap (nsmulAddMonoidHom l)) (d := d) fun v _ => h2 v
  refine ⟨k, H, sup_le h1 (by rintro _ ⟨x, rfl⟩; exact xMemW (H := H) (map_nsmul natDegreeBound l x) (h6Impl _)), h6Impl,
    fun v q => q.elim (h3 v) fun q => ?_, h5⟩
  obtain ⟨w, rfl⟩ := finrankBoundEqV (algebraMap L K) v
  exact h4 w (sp w q)

end PureShimura.SubmoduleMatrixCondition_3
