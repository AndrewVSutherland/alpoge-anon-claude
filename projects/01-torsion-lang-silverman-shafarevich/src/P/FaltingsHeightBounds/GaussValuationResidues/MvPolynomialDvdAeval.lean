import P.FaltingsHeightBounds.GaussValuationResidues.MonotoneFactorialCondition

open ChartsAndUniformization subgroupInProof_3 ThetaConstants.repEqZero Matrix Module
noncomputable section
namespace Arithmetic.AbelianHeights.Dual
namespace MatrixAddSubgroupCondition_4

variable {m : ℕ}

theorem dualIdentity (τ : Matrix (Fin m) (Fin m) ℂ) (a : ZmultiplesCarrier (Fin m)) :
    ThetaCharacteristics.K.mapsToIdentity τ (existsEncArr a) = τ *ᵥ (fun i => (a.1 i : ℂ)) + fun i => (a.2 i : ℂ) := by
  show τ *ᵥ (fun i => ((a.1 i : ℝ) : ℂ)) + (fun i => ((a.2 i : ℝ) : ℂ)) = _
  simp only [Complex.ofReal_ratCast]

def addMonoidHomMk_11 (τ : Matrix (Fin m) (Fin m) ℂ) : ZmultiplesCarrier (Fin m) →+ (Fin m → ℂ) :=
  AddMonoidHom.mk' (fun a => ThetaCharacteristics.K.mapsToIdentity τ (existsEncArr a)) fun a b => by
    have h : ∀ u v : Fin m → ℚ, (fun i => ((u + v) i : ℂ)) = (fun i => (u i : ℂ)) + fun i => (v i : ℂ) :=
      fun u v => funext fun i => by simp
    rw [dualIdentity, dualIdentity, dualIdentity, Prod.fst_add, Prod.snd_add, h, h, mulVec_add]
    abel

theorem memZmultiplesIffEq (τ : Matrix (Fin m) (Fin m) ℂ) (a : ZmultiplesCarrier (Fin m)) :
    addMonoidHomMk_11 τ a = ThetaCharacteristics.K.mapsToIdentity τ (existsEncArr a) := rfl

theorem dualEqInl (τ : Matrix (Fin m) (Fin m) ℂ) (q : Fin m ⊕ Fin m → ℚ) :
    Dual.mapsToIdentity τ q = addMonoidHomMk_11 τ (q ∘ Sum.inl, q ∘ Sum.inr) := by
  rw [memZmultiplesIffEq, dualIdentity]
  ext i
  simp [Dual.mapsToIdentity, fromCols_mulVec, Function.comp_def]

theorem dualIdentity_7 (τ : Matrix (Fin m) (Fin m) ℂ) (b : ZmultiplesCarrier (Fin m)) :
    Dual.mapsToIdentity τ (Sum.elim b.1 b.2) = addMonoidHomMk_11 τ b := by
  rw [dualEqInl, Sum.elim_comp_inl, Sum.elim_comp_inr]

theorem conjIdentityEqInl (l q : Fin m ⊕ Fin m → ℚ) :
    conjIdentity l q = subIsSymm (l ∘ Sum.inl, l ∘ Sum.inr) (q ∘ Sum.inl, q ∘ Sum.inr) := by
  simp [conjIdentity, subIsSymm, dotProduct, Finset.sum_sub_distrib]

theorem unfoldDotProductCommEq (a b : ZmultiplesCarrier (Fin m)) : subIsSymm a b = -subIsSymm b a := by
  unfold subIsSymm
  rw [dotProduct_comm a.1, dotProduct_comm a.2]
  ring

theorem bijectiveCondition_2 {τ : Matrix (Fin m) (Fin m) ℂ} {b : ZmultiplesCarrier (Fin m)} (h : b ∈ ChartsAndUniformization.submoduleInProof_19 _) :
    BijectiveCondition τ 1 (addMonoidHomMk_11 τ b) := by
  obtain ⟨h₁, h₂⟩ := AddSubgroup.mem_prod.1 h
  choose k₁ e₁ using fun i => AddSubgroup.mem_zmultiples_iff.1 ((AddSubgroup.mem_pi _).1 h₁ i trivial)
  choose k₂ e₂ using fun i => AddSubgroup.mem_zmultiples_iff.1 ((AddSubgroup.mem_pi _).1 h₂ i trivial)
  refine ⟨Sum.elim k₁ k₂, ?_⟩
  rw [dualEqInl]
  congr 1
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
  · simp [← e₁ i]
  · simp [← e₂ i]

theorem zIdentity_102 {τ : Matrix (Fin m) (Fin m) ℂ} {z : Fin m → ℂ} (h : BijectiveCondition τ 1 z) :
    ∃ b ∈ ChartsAndUniformization.submoduleInProof_19 (Fin m), z = addMonoidHomMk_11 τ b := by
  obtain ⟨k, rfl⟩ := h
  refine ⟨(fun i => (k (.inl i) : ℚ), fun i => (k (.inr i) : ℚ)),
    AddSubgroup.mem_prod.2 ⟨(AddSubgroup.mem_pi _).2 fun i _ => AddSubgroup.mem_zmultiples_iff.2
      ⟨k (.inl i), by simp⟩, (AddSubgroup.mem_pi _).2 fun i _ => AddSubgroup.mem_zmultiples_iff.2
      ⟨k (.inr i), by simp⟩⟩, ?_⟩
  rw [dualEqInl]
  congr 1
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_) <;> simp

def mvPolynomialDvdAeval {E : Type} [AddCommGroup E] (a : Matrix (Fin 4) (Fin 4) ℤ) (x : Fin 8 → E) :
    Bool × Fin 4 → E := fun p =>
  cond p.1 (x (p.2.castAdd 4)) (x (p.2.natAdd 4) - ∑ j, a p.2 j • x (j.castAdd 4))

theorem mvPolynomialInductionOnEq_2 {E F : Type} [AddCommGroup E] [AddCommGroup F] (f : E →+ F)
    (a : Matrix (Fin 4) (Fin 4) ℤ) (x : Fin 8 → E) (p : Bool × Fin 4) :
    f (mvPolynomialDvdAeval a x p) = mvPolynomialDvdAeval a (fun k => f (x k)) p := by
  obtain ⟨_ | _, i⟩ := p <;> simp [mvPolynomialDvdAeval, map_sub, map_sum, map_zsmul]

theorem addCasesInProof_2 {E : Type} [AddCommGroup E] (a : Matrix (Fin 4) (Fin 4) ℤ)
    (y : Bool × Fin 4 → E) : mvPolynomialDvdAeval a (Fin.addCases (m := 4) (n := 4) (fun i => y (true, i))
      fun i => y (false, i) + ∑ j, a i j • y (true, j)) = y := by
  refine funext fun p => ?_
  obtain ⟨_ | _, i⟩ := p <;>
    simp only [mvPolynomialDvdAeval, cond_true, cond_false, Fin.addCases_left, Fin.addCases_right, add_sub_cancel_right]

end MatrixAddSubgroupCondition_4

open MatrixAddSubgroupCondition_4 in
theorem isoLin : MatrixAddSubgroupCondition_4 := by
  intro g l Ω W L φ Λ hEmbIdentity _ iso gEqInl ⟨a, sh⟩ hΛ hL
  choose N hN using fun k => iso.lin k
  let Ψ : (Fin (8 * g) → ℂ) →ₗ[ℂ] Bool × Fin 4 → Fin g → ℂ :=
    LinearMap.pi fun p => cond p.1 (N (p.2.castAdd 4)).mulVecLin
      ((N (p.2.natAdd 4)).mulVecLin - ∑ j, (a p.2 j : ℂ) • (N (j.castAdd 4)).mulVecLin)
  have hMemZmultiplesIff_2 : ∀ w, Ψ w = mvPolynomialDvdAeval a fun k => N k *ᵥ w := fun w => by
    refine funext fun p => ?_
    obtain ⟨_ | _, i⟩ := p <;> simp [Ψ, mvPolynomialDvdAeval, LinearMap.sum_apply, Int.cast_smul_eq_zsmul]
  have hΨ : ∀ b, Ψ (addMonoidHomMk_11 W b) = fun p => addMonoidHomMk_11 Ω (mvPolynomialDvdAeval a (fun k => φ k b) p) := fun b => by
    refine funext fun p => ?_
    rw [hMemZmultiplesIff_2, mvPolynomialInductionOnEq_2]
    exact congrArg (fun x => mvPolynomialDvdAeval a x p) (funext fun k => (hN k b).symm)
  have hitImpl : ∀ y : Bool × Fin 4 → ZmultiplesCarrier (Fin g), ∃ b, mvPolynomialDvdAeval a (fun k => φ k b) = y := fun y => by
    obtain ⟨b, hb⟩ := gEqInl (Fin.addCases (m := 4) (n := 4) (fun i => y (true, i))
      fun i => y (false, i) + ∑ j, a i j • y (true, j))
    exact ⟨b, (congrArg (mvPolynomialDvdAeval a) (funext hb)).trans (addCasesInProof_2 a y)⟩
  obtain ⟨P, hP⟩ := ThetaCharacteristics.K.subringMvPolynomial.algebraMapEqAeval hEmbIdentity
  have dense : DenseRange fun y : Bool × Fin 4 → ZmultiplesCarrier (Fin g) => fun p => addMonoidHomMk_11 Ω (y p) := by
    have hd : DenseRange (addMonoidHomMk_11 Ω) := by
      have : ⇑(addMonoidHomMk_11 Ω) = P ∘ existsEncArr := funext fun b => (congrFun hP (existsEncArr b)).symm
      rw [this]
      exact P.surjective.denseRange.comp denseRangeInProof_3 P.continuous
    exact DenseRange.piMap (ι := Bool × Fin 4) fun _ => hd
  have surjectiveMulVec : Function.Surjective Ψ := by
    rw [← LinearMap.range_eq_top, eq_top_iff]
    intro z _
    refine closure_minimal ?_ (LinearMap.range Ψ).closed_of_finiteDimensional (dense z)
    rintro _ ⟨y, rfl⟩
    obtain ⟨b, rfl⟩ := hitImpl y
    exact LinearMap.mem_range.2 ⟨_, hΨ b⟩
  have inj : Function.Injective Ψ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (by simp [Module.finrank_pi_fintype]; try ring)).2 surjectiveMulVec
  let e := LinearEquiv.ofBijective Ψ ⟨inj, surjectiveMulVec⟩
  have he : ∀ w, e w = Ψ w := fun _ => rfl
  let T := e.symm
  have hT : ∀ z, Ψ (T z) = z := fun z => by
    rw [← he]
    exact e.apply_symm_apply z
  have hT' : ∀ w, T (Ψ w) = w := fun w => by
    rw [← he]
    exact e.symm_apply_apply w
  have hMemZmultiplesIff_3 : ∀ b ∈ L, addMonoidHomMk_11 Ω b ∈ Λ := fun b h => by
    rw [← dualIdentity_7]
    exact (hL b).2 h
  have hMemZmultiplesIff : ∀ z ∈ Λ, ∃ r ∈ L, z = addMonoidHomMk_11 Ω r := fun z h => by
    obtain ⟨r, -, rfl⟩ := zIdentity_102 (hΛ z h)
    refine ⟨r, (hL r).1 ?_, rfl⟩
    rw [dualIdentity_7]
    exact h
  have dual : ∀ c, AddSubgroupCondition L c → DetIdentityCondition Ω Λ (addMonoidHomMk_11 Ω c) := fun c h => by
    refine ⟨Sum.elim c.1 c.2, (dualIdentity_7 Ω c).symm, fun l o => ?_⟩
    have mem : (l ∘ Sum.inl, l ∘ Sum.inr) ∈ L := (hL _).1 (by
      show Dual.mapsToIdentity Ω (Sum.elim (l ∘ Sum.inl) (l ∘ Sum.inr)) ∈ Λ
      rwa [Sum.elim_comp_inl_inr])
    obtain ⟨k, hk⟩ := h _ mem
    refine ⟨-k, ?_⟩
    rw [conjIdentityEqInl, Sum.elim_comp_inl, Sum.elim_comp_inr, unfoldDotProductCommEq, Prod.mk.eta, hk, Int.cast_neg]
  have du : ∀ q, (∀ l, Dual.mapsToIdentity Ω l ∈ Λ → ∃ k : ℤ, conjIdentity l q = k) →
      AddSubgroupCondition L (q ∘ Sum.inl, q ∘ Sum.inr) := fun q h => by
    intro b mem
    obtain ⟨k, hk⟩ := h (Sum.elim b.1 b.2) ((hL b).2 mem)
    rw [conjIdentityEqInl, Sum.elim_comp_inl, Sum.elim_comp_inr, Prod.mk.eta] at hk
    exact ⟨-k, by rw [unfoldDotProductCommEq, hk, Int.cast_neg]⟩
  refine ⟨T, fun z => ⟨fun hz j => ?_, fun hz => ?_⟩⟩
  · obtain ⟨b, hb, e⟩ := zIdentity_102 hz
    have s := (sh b).1 hb j
    have hz' : z = Ψ (addMonoidHomMk_11 W b) := by rw [← e, hT]
    rw [hz', hΨ]
    exact ⟨hMemZmultiplesIff_3 _ s.2, dual _ s.1⟩
  · choose r hr erImpl using fun j => hMemZmultiplesIff _ (hz j).1
    have hd : ∀ j, ∃ q, z (true, j) = Dual.mapsToIdentity Ω q ∧
        ∀ l, Dual.mapsToIdentity Ω l ∈ Λ → ∃ k : ℤ, conjIdentity l q = k := fun j => (hz j).2
    choose q eq' hq using hd
    obtain ⟨b, hb⟩ := hitImpl fun p => cond p.1 (q p.2 ∘ Sum.inl, q p.2 ∘ Sum.inr) (r p.2)
    have e : T z = addMonoidHomMk_11 W b := by
      have : z = Ψ (addMonoidHomMk_11 W b) := by
        rw [hΨ, hb]
        refine funext fun p => ?_
        obtain ⟨_ | _, j⟩ := p
        · exact erImpl j
        · exact (eq' j).trans (dualEqInl Ω (q j))
      rw [this, hT']
    rw [e]
    refine bijectiveCondition_2 ((sh b).2 fun j => ?_)
    have h₁ := congrFun hb (true, j)
    have h₂ := congrFun hb (false, j)
    simp only [mvPolynomialDvdAeval, cond_true, cond_false] at h₁ h₂
    rw [h₁, h₂]
    exact ⟨du _ (hq j), hr j⟩

end Arithmetic.AbelianHeights.Dual
