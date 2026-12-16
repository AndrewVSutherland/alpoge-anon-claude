import P.EffectiveAbelianVarieties.RationalPeriodLattices.SubmoduleCondition
import P.EffectiveAbelianVarieties.RationalPeriodLattices.FinrankLeCard

namespace ExplicitAbelianVarieties

open ThetaCharacteristics.K ChartsAndUniformization Matrix

variable {g n : ℕ} {σ τ : RingAut ℂ} {u v : AddMonoid.End (SubmoduleCarrier_2 g)} {F G H : V (Fin g) → ℂ}
  {a a' a'' : ZmultiplesCarrier (Fin g)}

private theorem MatrixAlgCondition.right (h : MatrixAlgCondition (v * u) n a a'') (k : MatrixAlgCondition u n a a') : MatrixAlgCondition v n a' a'' :=
  (congrArg v k).symm.trans h

private theorem MatrixAlgCondition.computableGtReverse (h : MatrixAlgCondition v n a a') (one : u * v = 1) : MatrixAlgCondition u n a' a :=
  MatrixAlgCondition.right (one ▸ rfl) h

private theorem NullCondition.mul (h : NullCondition τ v G H) (k : NullCondition σ u F G) : NullCondition (τ * σ) (v * u) F H := by
  intro n n₀ a a'' ha p
  obtain ⟨a', q⟩ := existsQuotientAddGroupMkSurjective u (mul_ne_zero two_ne_zero n₀) a
  rw [RingAut.mul_apply, k n n₀ a a' ha q, h n n₀ a' a'' (q.targetNonneg (by positivity) ha) (p.right q)]

private theorem NullCondition.fderivIdentity (h : NullCondition σ u F G) (one : u * v = 1) : NullCondition σ⁻¹ v G F := fun n n₀ a a' ha p => by
  rw [← h n n₀ a' a (p.targetNonneg (by positivity) ha) (p.computableGtReverse one)]
  exact σ.symm_apply_apply _

private theorem SubmoduleCondition_60.mul (h : SubmoduleCondition_60 τ v) (k : SubmoduleCondition_60 σ u) : SubmoduleCondition_60 (τ * σ) (v * u) := by
  intro n n₀ a a'' b b'' ha hb p p'
  obtain ⟨a', q⟩ := existsQuotientAddGroupMkSurjective u (mul_ne_zero two_ne_zero n₀) a
  obtain ⟨b', q'⟩ := existsQuotientAddGroupMkSurjective u (mul_ne_zero two_ne_zero n₀) b
  rw [RingAut.mul_apply, k n n₀ a a' b b' ha hb q q', h n n₀ a' a'' b' b'' (q.targetNonneg (by positivity) ha)
    (q'.targetNonneg (by positivity) hb) (p.right q) (p'.right q')]

private theorem SubmoduleCondition_60.fderivIdentity (h : SubmoduleCondition_60 σ u) (one : u * v = 1) : SubmoduleCondition_60 σ⁻¹ v := by
  intro n n₀ a a' b b' ha hb p p'
  rw [← h n n₀ a' a b' b (p.targetNonneg (by positivity) ha) (p'.targetNonneg (by positivity) hb) (p.computableGtReverse one) (p'.computableGtReverse one)]
  exact σ.symm_apply_apply _

theorem SubmoduleCondition_60.idealOfVarsIdentity (h : SubmoduleCondition_60 σ u) : ∃ v, u * v = 1 ∧ v * u = 1 := by
  have inj : Function.Injective u := (injective_iff_map_eq_zero u).2 fun y hy => by
    obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective y
    obtain ⟨n, n₀, hn⟩ := PadicAlgClRingAutTheory.finitePlaceEqAlgebraMap a
    have m₀ := mul_ne_zero two_ne_zero n₀
    obtain ⟨a', p⟩ := existsQuotientAddGroupMkSurjective u m₀ a
    have k : ∀ x : ZmultiplesCarrier (Fin g), (2 * n) • (((2 * n : ℕ) : ℚ)⁻¹ • x : ZmultiplesCarrier (Fin g)) = x := fun x => by
      rw [← Nat.cast_smul_eq_nsmul ℚ, smul_inv_smul₀ (Nat.cast_ne_zero.2 m₀)]
    have mem : a' ∈ submoduleInProof_19 _ := by
      rw [← QuotientAddGroup.eq_zero_iff, ← k a', QuotientAddGroup.mk_nsmul, ← show _ = _ from p, ← map_nsmul,
        ← QuotientAddGroup.mk_nsmul, k, hy]
    have int : ∀ b ∈ submoduleInProof_19 _, subIsSymm a b ∈ AddSubgroup.zmultiples 1 := fun b hb => by
      obtain ⟨b', q⟩ := existsQuotientAddGroupMkSurjective u m₀ b
      obtain ⟨s, -, hs, -⟩ := PadicAlgClRingAutTheory.existsDotProduct mem (one_smul ℕ b' ▸ q.targetNonneg m₀ (nsmul_mem hb 1))
      have e := h n n₀ a a' b b' hn (nsmul_mem hb n) p q
      obtain ⟨z, hz⟩ := Complex.exp_eq_one_iff.1 (show ex ((subIsSymm a b : ℚ) + (subIsSymm a b : ℚ)) = 1 from σ.injective (by
        rw [addEqMul_2, map_mul, e, hs, ← addEqMul_2, ← two_mul, Rat.cast_intCast, mulEqOne_10, map_one]))
      refine ⟨z, (zsmul_one z).trans (Rat.cast_injective (α := ℂ) (mul_right_cancel₀ Complex.two_pi_I_ne_zero ?_))⟩
      rw [Rat.cast_intCast]
      linear_combination -hz
    have unit : ∀ i, (Pi.single i 1 : Fin g → ℚ) ∈ AddSubgroup.pi Set.univ fun _ => AddSubgroup.zmultiples 1 :=
      fun i => AddSubgroup.single_mem_pi i _ |>.2 fun _ => AddSubgroup.mem_zmultiples 1
    refine (QuotientAddGroup.eq_zero_iff _).2 ⟨fun i _ => ?_, fun i _ => ?_⟩
    · simpa [subIsSymm] using int (0, Pi.single i 1) ⟨zero_mem _, unit i⟩
    · simpa [subIsSymm] using int (Pi.single i 1, 0) ⟨unit i, zero_mem _⟩
  have gEqInl : Function.Surjective u := fun y => by
    obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective y
    obtain ⟨n, n₀, hn⟩ := PadicAlgClRingAutTheory.finitePlaceEqAlgebraMap a
    exact (((ThetaConstants.repEqZero.submoduleLePow_4 (g := g) n₀).1.injOn_iff_bijOn_of_mapsTo (f := u) fun y (hy : n • y = 0) =>
      show n • u y = 0 by rw [← map_nsmul, hy, map_zero]).1 inj.injOn).surjOn
        ((QuotientAddGroup.eq_zero_iff _).2 hn : n • (a : SubmoduleCarrier_2 g) = 0) |>.imp fun _ => And.right
  let e := AddEquiv.ofBijective u ⟨inj, gEqInl⟩
  exact ⟨e.symm.toAddMonoidHom, AddMonoidHom.ext e.apply_symm_apply, AddMonoidHom.ext e.symm_apply_apply⟩

private theorem sumEqProd_18 {I : Type} (s : Finset I) (x : I → ℚ) : ex (∑ i ∈ s, x i : ℚ) = ∏ i ∈ s, ex (x i) := by
  simp only [ex, Rat.cast_sum, Finset.mul_sum, Complex.exp_sum]

private theorem encardIdentity_3 {h : ℕ} {I : Type} [Fintype I] [DecidableEq I] [MulAction (RingAut ℂ) I]
    (ε : Fin h ≃ Fin g × I) {Ω : I → Matrix (Fin g) (Fin g) ℂ} (mvPowerSeriesPderiv : ∀ i, subringMvPolynomial (Ω i))
    (m : RingAut ℂ → I → AddMonoid.End (SubmoduleCarrier_2 g)) (one : ∀ i, m 1 i = 1)
    (mul : ∀ σ τ i, m (σ * τ) i = m σ i * m τ (σ⁻¹ • i)) (pair : ∀ σ i, SubmoduleCondition_60 σ (m σ i))
    {F : I → V (Fin g) → ℂ} (F₀ : ∀ i, F i ≠ 0) (form : ∀ i, ActionCondition (Ω i) (submoduleInProof_19 _) (2 ^ 2) (F i))
    (conj : ∀ σ i, ∃ G, ActionCondition (Ω i) (submoduleInProof_19 _) (2 ^ 2) G ∧ NullCondition σ (m σ i) (F (σ⁻¹ • i)) G) :
    ∃ Y : SubgroupRingAutMatrixActionData h 1 ⊤,
      {y : I → SubmoduleCarrier_2 g | ∀ σ i, m σ i (y (σ⁻¹ • i)) = y i}.encard ≤ Y.isLocalRingIdentity.encard := by
  obtain ⟨Q, hQ⟩ := existsAddMonoidHomMk_4 ε
  obtain ⟨A, hA⟩ : ∃ A : RingAut ℂ → AddMonoid.End (SubmoduleCarrier_2 h), ∀ σ y i, Q (A σ y) i = m σ i (Q y (σ⁻¹ • i)) :=
    ⟨fun σ => Q.symm.toAddMonoidHom.comp ((AddMonoidHom.pi fun i => (m σ i).comp
      (Pi.evalAddMonoidHom (fun _ => SubmoduleCarrier_2 g) (σ⁻¹ • i))).comp Q.toAddMonoidHom),
      fun σ y i => congrFun (Q.apply_symm_apply _) i⟩
  have atTopAlgebraMap : ∀ {σ n a a'}, MatrixAlgCondition (A σ) n a a' → ∀ i,
      MatrixAlgCondition (m σ i) n (finrankLeCard ε (σ⁻¹ • i) a) (finrankLeCard ε i a') := fun {σ n a a'} p i => by
    have := hA σ ((n : ℚ)⁻¹ • a : ZmultiplesCarrier (Fin h)) i
    rw [show _ = _ from p, hQ, hQ] at this
    exact this.symm
  have mem : ∀ {n : ℕ} {a}, n • a ∈ submoduleInProof_19 (Fin h) → ∀ i, n • finrankLeCard ε i a ∈ submoduleInProof_19 (Fin g) := fun k i =>
    ⟨fun _ _ => k.1 _ trivial, fun _ _ => k.2 _ trivial⟩
  choose G hG carry using conj
  refine ⟨⟨matrixInProof_361 ε Ω, submoduleInProof_19 _, ⟨⟨fun σ => A σ, AddMonoidHom.ext fun y => Q.injective (funext fun i => ?_)⟩,
    fun σ τ => AddMonoidHom.ext fun y => Q.injective (funext fun i => ?_)⟩, matrixInProof_397 ε mvPowerSeriesPderiv, one_ne_zero,
    le_rfl, fun l hl => nsmul_mem hl 1, fun σ a b => ?_, fun σ => ⟨2, two_ne_zero, _, prodNeZero_4 ε F₀, _,
      latticeGtForm ε form, latticeGtForm ε (hG σ), fun a => ?_⟩⟩,
    Set.encard_le_encard_of_injOn (f := Q.symm) (fun y hy σ => Q.injective (funext fun i => ?_)) Q.symm.injective.injOn⟩
  · exact (hA 1 y i).trans (by rw [one, inv_one, one_smul]; rfl)
  · refine (hA (σ * τ) y i).trans (Eq.trans ?_ (hA σ (A τ y) i).symm)
    rw [hA, mul, _root_.mul_inv_rev, mul_smul]
    rfl
  · obtain ⟨n, n₀, ha⟩ := PadicAlgClRingAutTheory.finitePlaceEqAlgebraMap a
    obtain ⟨k, k₀, hb⟩ := PadicAlgClRingAutTheory.finitePlaceEqAlgebraMap b
    refine ⟨2 * (n * k), by positivity, fun a' b' p q => ?_⟩
    rw [sumIdentity_164 ε, sumIdentity_164 ε, sumEqProd_18, sumEqProd_18, map_prod, ← Equiv.prod_comp (MulAction.toPerm σ.1⁻¹)]
    exact Finset.prod_congr rfl fun i _ => pair σ i _ (by positivity) _ _ _ _
      (mem (mul_nsmul a n k ▸ nsmul_mem ha k) _) (mem (mul_smul n k b ▸ nsmul_mem hb n) _) (atTopAlgebraMap p i) (atTopAlgebraMap q i)
  · obtain ⟨n, n₀, ha⟩ := PadicAlgClRingAutTheory.finitePlaceEqAlgebraMap a
    refine ⟨2 * n, by positivity, fun a' p => ?_⟩
    rw [map_prod, ← Equiv.prod_comp (MulAction.toPerm σ.1⁻¹)]
    exact Finset.prod_congr rfl fun i _ => carry σ i n n₀ _ _ (mem ha _) (atTopAlgebraMap p i)
  · exact (hA σ _ i).trans (by rw [Q.apply_symm_apply, hy])

theorem pairingConjugate : IndexEncardCondition := by
  classical
  rintro g Γ ⟨Ω₀, L, α, s₀, k₀, le, ge, pairing, conjugate⟩ index
  obtain rfl : L = submoduleInProof_19 _ := le.antisymm fun l hl => one_smul ℕ l ▸ ge l hl
  set X : SubgroupRingAutMatrixActionData g 1 Γ := ⟨Ω₀, _, α, s₀, k₀, le, ge, pairing, conjugate⟩
  have := Subgroup.fintypeOfIndexNeZero index
  choose Ω u mvPowerSeriesPderiv pair coord using fun i : RingAut ℂ ⧸ Γ => lamIffDerivation s₀ i.out
  choose v right left using fun i => (pair i).idealOfVarsIdentity
  have transport : ∀ i F, ActionCondition Ω₀ (submoduleInProof_19 _) (2 ^ 2) F →
      ∃ G, ActionCondition (Ω i) (submoduleInProof_19 _) (2 ^ 2) G ∧ NullCondition i.out (u i) F G := fun i F hF => by
    obtain ⟨c, -, rfl, -⟩ := X.powEqSum two_ne_zero even_two hF
    choose G hG carry using fun b : toLexInProof (Fin g) (2 * 1) => coord i (natDegreeEqEval b) (AddSubAssocZsmulOneTheory.castNeZeroFieldSimpMem two_ne_zero b)
    refine ⟨∑ b, i.out (c b) • G b, (submoduleInProof_79 _ _ _).sum_mem fun b _ => (submoduleInProof_79 _ _ _).smul_mem _ (hG b),
      fun n n₀ a a' ha p => ?_⟩
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_sum, map_mul]
    exact Finset.sum_congr rfl fun b _ => congrArg _ (carry b n n₀ a a' ha p)
  let γ (σ : RingAut ℂ) (i : RingAut ℂ ⧸ Γ) : Γ := ⟨i.out⁻¹ * (σ * (σ⁻¹ • i).out), QuotientGroup.eq.1 (by
    rw [← smul_eq_mul, MulAction.Quotient.coe_smul_out, smul_inv_smul, QuotientGroup.out_eq'])⟩
  have split : ∀ σ i, i.out * ((γ σ i).1 * (σ⁻¹ • i).out⁻¹) = σ := fun σ i => by simp [γ, mul_assoc]
  obtain ⟨ρ, hρ, -⟩ := X.actionIdentity two_ne_zero even_two
  have base : ActionCondition Ω₀ (submoduleInProof_19 _) (2 ^ 2) (isOfFinOrderEqValuationIdentity Ω₀ 2 0) :=
    X.latticeInProof even_two fun l _ => ⟨0, by simp [subIsSymm]⟩
  choose F form carry using fun i => transport i _ base
  obtain ⟨Y, hY⟩ := encardIdentity_3 (finProdFinEquiv.symm.trans ((Equiv.refl _).prodCongr
    (Finite.equivFinOfCardEq Γ.index_eq_card.symm).symm)) mvPowerSeriesPderiv (fun σ i => u i * (α (γ σ i) * v (σ⁻¹ • i)))
    (fun i => by rw [show γ 1 i = 1 from Subtype.ext (by simp [γ]), map_one, one_mul, inv_one, one_smul, right])
    (fun σ τ i => by
      rw [show γ (σ * τ) i = γ σ i * γ τ (σ⁻¹ • i) from Subtype.ext (by simp [γ, mul_assoc, mul_smul]), map_mul,
        mul_assoc (u i), mul_assoc (α _) (v _), ← mul_assoc (v _), left, one_mul, _root_.mul_inv_rev, mul_smul,
        mul_assoc])
    (fun σ i => (congrArg (SubmoduleCondition_60 · _) (split σ i)).mp ((pair i).mul (SubmoduleCondition_60.mul
      (fun _ n₀ _ _ _ _ => X.pairingMonoEq n₀) ((pair _).fderivIdentity (right _)))))
    (fun i z => valueNeZero_52 s₀ two_ne_zero 0 (fEqZero s₀ base.1 fun a => by
      obtain ⟨n, n₀, ha⟩ := PadicAlgClRingAutTheory.finitePlaceEqAlgebraMap a
      obtain ⟨a', p⟩ := existsQuotientAddGroupMkSurjective (u i) (mul_ne_zero two_ne_zero n₀) a
      exact (map_eq_zero i.out).1 ((carry i n n₀ a a' ha p).trans (congrFun z _)))) form fun σ i =>
    (transport i _ (ρ (γ σ i) ⟨_, base⟩).2).imp fun G k => ⟨k.1, (congrArg (NullCondition · _ _ _) (split σ i)).mp
      (k.2.mul (NullCondition.mul (fun _ n₀ _ _ => X.oneNeZeroOneSmulEq (ρ (γ σ i) ⟨_, base⟩).2 (hρ _ _) n₀)
        ((carry _).fderivIdentity (right _))))⟩
  refine ⟨Y, le_trans ?_ hY⟩
  refine Set.encard_le_encard_of_injOn (f := fun y i => u i y) (fun y hy σ i => congrArg (u i)
    ((congrArg (α _) (DFunLike.congr_fun (left _) y)).trans (hy _))) fun x _ y _ e => ?_
  exact (DFunLike.congr_fun (left default) x).symm.trans ((congrArg (v default) (congrFun e default)).trans
    (DFunLike.congr_fun (left default) y))

end ExplicitAbelianVarieties
