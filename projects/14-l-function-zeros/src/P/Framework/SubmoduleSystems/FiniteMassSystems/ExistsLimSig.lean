module

public import P.Framework.ArakelovDegreeBounds.FiltrationHeights.SubBound

@[expose] public section

open Filter Topology
noncomputable section
namespace ArithmeticProofFramework.ComplSubsetComplComplUnionTheory
universe u
open SubmoduleSystem SubmoduleSystem.Sub FiniteMassSubmoduleSystem

section Elements
variable {R : Type} [CommRing R] {M : SubmoduleSystem.{u} R} {ι : Type} [Fintype ι]

theorem monotoneLLe (f : M.subalgebraEnd) {A B : M.Sub ι} (h : A ≤ B) : A.subInProof_3 f ≤ B.subInProof_3 f :=
  (SubmoduleSystem.Sub.galoisConnectionSub f).monotone_l h

theorem negMemLeAntisymmEq (f : M.subalgebraEnd) (A : M.Sub ι) : A.subInProof_3 (-f) = A.subInProof_3 f := by
  refine SubmoduleSystem.Sub.ext fun y => ?_
  simp only [SubmoduleSystem.Sub.iffIffSub]
  constructor <;> rintro ⟨x, hx, rfl⟩ <;> exact ⟨-x, A.1.neg_mem hx, by funext i; simp⟩

theorem subBound_9 (f g : M.subalgebraEnd) :
    (⊤ : M.Sub ι).subInProof_3 (f * g) ≤ (⊤ : M.Sub ι).subInProof_3 f :=
  (SubmoduleSystem.Sub.mulIdentity_15 f g ⊤).trans_le (monotoneLLe f le_top)

theorem subIff_8 {f : M.subalgebraEnd} : (⊤ : M.Sub Unit).subInProof_3 f = ⊥ ↔ f = 0 := by
  refine ⟨fun h => Subtype.ext (LinearMap.ext fun w => ?_), fun h => h ▸ SubmoduleSystem.Sub.botIdentity _⟩
  have hw :=
    SubmoduleSystem.Sub.xMembership_4.1 h.le _ (SubmoduleSystem.Sub.iffIffSub.2 ⟨fun _ : Unit => w, SubmoduleSystem.Sub.xMemSub _, rfl⟩)
  exact congrFun (SubmoduleSystem.Sub.subIff_3.1 hw) ()

theorem subIdentity_68 (f : M.subalgebraEnd) :
    (⊤ : M.Sub ι).subInProof_3 f = ((⊤ : M.Sub Unit).subInProof_3 f).pow ι := by
  simpa using SubmoduleSystem.Sub.subMatrixEq_4 (ι := ι) f ⊤

theorem linearMapCongrFunEq_3 {e : M.subalgebraEnd} (he : e * e = e) {x : ι → M.W}
    (hx : x ∈ ((⊤ : M.Sub ι).subInProof_3 e).1) (i : ι) : e.1 (x i) = x i := by
  obtain ⟨y, -, rfl⟩ := SubmoduleSystem.Sub.iffIffSub.1 hx
  exact LinearMap.congr_fun (congrArg Subtype.val he) (y i)

theorem valueEqZero_272 {e e' : M.subalgebraEnd} (h : e * e' = 0) {x : ι → M.W}
    (hx : x ∈ ((⊤ : M.Sub ι).subInProof_3 e').1) (i : ι) : e.1 (x i) = 0 := by
  obtain ⟨y, -, rfl⟩ := SubmoduleSystem.Sub.iffIffSub.1 hx
  exact LinearMap.congr_fun (congrArg Subtype.val h) (y i)

theorem subIdentity_71 {e e' : M.subalgebraEnd} (he : e * e = e) (heImpl : e' * e' = e') (h : e * e' = 0)
    (h' : e' * e = 0) :
    (⊤ : M.Sub ι).subInProof_3 (e + e') = (⊤ : M.Sub ι).subInProof_3 e ⊔ (⊤ : M.Sub ι).subInProof_3 e' ∧
      (⊤ : M.Sub ι).subInProof_3 e ⊓ (⊤ : M.Sub ι).subInProof_3 e' = ⊥ := by
  refine ⟨le_antisymm (SubmoduleSystem.Sub.addBound_11 _ _ _) (sup_le ?_ ?_), eq_bot_iff.2 ?_⟩ <;>
    refine SubmoduleSystem.Sub.xMembership_4.2 fun x hx => ?_
  · exact SubmoduleSystem.Sub.iffIffSub.2 ⟨x, SubmoduleSystem.Sub.xMemSub _, funext fun i => by
      simp [linearMapCongrFunEq_3 he hx, valueEqZero_272 h' hx]⟩
  · exact SubmoduleSystem.Sub.iffIffSub.2 ⟨x, SubmoduleSystem.Sub.xMemSub _, funext fun i => by
      simp [linearMapCongrFunEq_3 heImpl hx, valueEqZero_272 h hx]⟩
  · rw [SubmoduleSystem.Sub.iffIff] at hx
    exact SubmoduleSystem.Sub.subIff_3.2 (funext fun i =>
      (linearMapCongrFunEq_3 he hx.1 i).symm.trans (valueEqZero_272 h hx.2 i))

theorem submoduleSystemEqBot {f : M.subalgebraEnd} (hf : Function.Injective f.1) (A : M.Sub ι) :
    A ⊓ subInProof_18 f ⊥ = ⊥ := by
  refine eq_bot_iff.2 (SubmoduleSystem.Sub.xMembership_4.2 fun x hx => SubmoduleSystem.Sub.subIff_3.2 (funext fun i => hf ?_))
  rw [SubmoduleSystem.Sub.iffIff, SubmoduleSystem.Sub.iffIffSub_2, SubmoduleSystem.Sub.subIff_3] at hx
  simpa using congrFun hx.2 i

theorem inrIff_10 (Γ : M.Sub (Unit ⊕ Unit)) (total : ∀ w, ∃ x ∈ Γ.1, x (.inl ()) = w)
    (single : ∀ x ∈ Γ.1, x (.inl ()) = 0 → x (.inr ()) = 0) :
    ∃ f : M.subalgebraEnd, ∀ x, x ∈ Γ.1 ↔ x (.inr ()) = f.1 (x (.inl ())) := by
  have uniq : ∀ x ∈ Γ.1, ∀ y ∈ Γ.1, x (.inl ()) = y (.inl ()) → x (.inr ()) = y (.inr ()) :=
    fun x hx y hy hxy => by simpa [sub_eq_zero] using single _ (Γ.1.sub_mem hx hy) (by simp [hxy])
  choose c hc algebraMapInProof_149 using total
  let g : M.W →ₗ[R] M.W :=
    { toFun := fun w => c w (.inr ())
      map_add' := fun a b => by
        simpa using uniq _ (hc (a + b)) _ (Γ.1.add_mem (hc a) (hc b)) (by simp [algebraMapInProof_149])
      map_smul' := fun r a => by
        simpa using uniq _ (hc (r • a)) _ (Γ.1.smul_mem r (hc a)) (by simp [algebraMapInProof_149]) }
  have key : ∀ x, x ∈ Γ.1 ↔ x (.inr ()) = g (x (.inl ())) := fun x =>
    ⟨fun hx => uniq x hx _ (hc _) (algebraMapInProof_149 _).symm, fun hx => by
      convert hc (x (.inl ()))
      ext (⟨⟨⟩⟩ | ⟨⟨⟩⟩)
      exacts [(algebraMapInProof_149 _).symm, hx]⟩
  exact ⟨⟨g, Γ.1, Γ.2, key⟩, key⟩

theorem fromColsEqComapSubmodule (f : M.subalgebraEnd) : (evalDistinctEqComapSubmodule f).map (selImpl R Sum.inl) = (⊤ : M.Sub Unit) := by
  refine eq_top_iff.2 (SubmoduleSystem.Sub.xMembership_4.2 fun y _ =>
    SubmoduleSystem.Sub.selIff.2 ⟨Sum.elim y fun _ => f.1 (y ()), SubmoduleSystem.comapSubmoduleIffInr.2 rfl, rfl⟩)

theorem selEqSub (f g : M.subalgebraEnd) :
    (evalDistinctEqComapSubmodule f ⊓ evalDistinctEqComapSubmodule g).map (selImpl R Sum.inl) = (⊥ : M.Sub Unit).subInProof_18 (f - g) := by
  refine SubmoduleSystem.Sub.ext fun y => ?_
  rw [SubmoduleSystem.Sub.selIff, SubmoduleSystem.Sub.iffIffSub_2, SubmoduleSystem.Sub.subIff_3]
  simp only [SubmoduleSystem.Sub.iffIff, SubmoduleSystem.comapSubmoduleIffInr]
  constructor
  · rintro ⟨x, ⟨h1, h2⟩, rfl⟩
    exact funext fun _ => show f.1 _ - g.1 _ = 0 from sub_eq_zero.2 (h1.symm.trans h2)
  · exact fun hy => ⟨Sum.elim y fun _ => f.1 (y ()), ⟨rfl, sub_eq_zero.1 (congrFun hy ())⟩, rfl⟩
end Elements

section absSubNonpos
variable {R : Type} [CommRing R] {M : FiniteMassSubmoduleSystem.{u} R} {ι : Type} [Fintype ι]

theorem addBound_38 (A B : M.Sub ι) : rank (A ⊔ B) ≤ rank A + rank B := by
  linarith [rank_sup_add_rank_inf A B, valueNonneg_5 (A ⊓ B)]

theorem valueNonneg_51 (f : M.toSubmoduleSystem.subalgebraEnd) (S : M.Sub ι) : rank (M := M) (S.subInProof_3 f) ≤ rank S := by
  linarith [subIdentity_6 f S, valueNonneg_5 (S ⊓ SubmoduleSystem.Sub.subInProof_18 f ⊥)]

theorem addZero_2 {f : M.toSubmoduleSystem.subalgebraEnd} (hf : Function.Injective f.1) (S : M.Sub ι) :
    rank (M := M) (S.subInProof_3 f) = rank S := by
  simpa [submoduleSystemEqBot hf, FiniteMassSubmoduleSystem.rank_bot] using (subIdentity_6 f S).symm

theorem selIdentity_5 {f : M.toSubmoduleSystem.subalgebraEnd} {G : M.Sub (Unit ⊕ Unit)} (h : G ≤ evalDistinctEqComapSubmodule f) :
    rank (G.map (selImpl R Sum.inl) : M.Sub Unit) = rank G := by
  have hk : G ⊓ SubmoduleSystem.Sub.comap (selImpl R Sum.inl) (⊥ : M.Sub Unit) = ⊥ := by
    refine eq_bot_iff.2 (SubmoduleSystem.Sub.xMembership_4.2 fun x hx => SubmoduleSystem.Sub.subIff_3.2 ?_)
    rw [SubmoduleSystem.Sub.iffIff, SubmoduleSystem.Sub.comapSubmoduleIff_2, SubmoduleSystem.Sub.subIff_3] at hx
    have h0 : x (.inl ()) = 0 := congrFun hx.2 ()
    have h1 := SubmoduleSystem.comapSubmoduleIffInr.1 (SubmoduleSystem.Sub.xMembership_4.1 h _ hx.1)
    ext (⟨⟨⟩⟩ | ⟨⟨⟩⟩) <;> simp [h1, h0]
  rw [rank_eq_rank_map_add_rank_inf_ker (selImpl R Sum.inl) G, hk, FiniteMassSubmoduleSystem.rank_bot, add_zero]

theorem selIdentityLeRfl (f : M.toSubmoduleSystem.subalgebraEnd) : rank (M := M) (evalDistinctEqComapSubmodule f) = M.mass := by
  rw [← selIdentity_5 (le_refl (evalDistinctEqComapSubmodule f)), fromColsEqComapSubmodule]
  rfl

theorem inrIff_2 (Γ : M.Sub (Unit ⊕ Unit)) (h₁ : rank (Γ.map (selImpl R Sum.inl) : M.Sub Unit) = M.mass)
    (h₂ : rank Γ = M.mass) : ∃ f : M.toSubmoduleSystem.subalgebraEnd, ∀ x, x ∈ Γ.1 ↔ x (.inr ()) = f.1 (x (.inl ())) := by
  have hkerImpl : Γ ⊓ SubmoduleSystem.Sub.comap (selImpl R Sum.inl) (⊥ : M.Sub Unit) = ⊥ :=
    (aEqB_4 bot_le (by rw [FiniteMassSubmoduleSystem.rank_bot]; linarith [rank_eq_rank_map_add_rank_inf_ker (selImpl R Sum.inl) Γ])).symm
  refine inrIff_10 (M := M.toSubmoduleSystem) Γ (fun w => ?_) (fun x hx h0 => ?_)
  · obtain ⟨x, hx, hxw⟩ := SubmoduleSystem.Sub.selIff.1 (SubmoduleSystem.Sub.xMembership_4.1
      (aEqB_4 le_top h₁.ge).ge _ (SubmoduleSystem.Sub.xMemSub fun _ : Unit => w))
    exact ⟨x, hx, congrFun hxw ()⟩
  · have hx' := SubmoduleSystem.Sub.xMembership_4.1 hkerImpl.le x
      (SubmoduleSystem.Sub.iffIff.2 ⟨hx, SubmoduleSystem.Sub.comapSubmoduleIff_2.2 (SubmoduleSystem.Sub.subIff_3.2 (funext fun _ => h0))⟩)
    exact congrFun (SubmoduleSystem.Sub.subIff_3.1 hx') _

theorem subMeet (f g : M.toSubmoduleSystem.subalgebraEnd) : RealValuedLattice.rankDistance (L := M.Sub (Unit ⊕ Unit)) (evalDistinctEqComapSubmodule f) (evalDistinctEqComapSubmodule g) =
    2 * rank ((⊤ : M.Sub Unit).subInProof_3 (f - g) : M.Sub Unit) := by
  have hA := selEqSub f g ▸ selIdentity_5 (G := evalDistinctEqComapSubmodule f ⊓ evalDistinctEqComapSubmodule g) inf_le_left
  have hk := subIdentity_6 (f - g) (⊤ : M.Sub Unit)
  rw [top_inf_eq] at hk
  have hm : rank (⊤ : M.Sub Unit) = M.mass := rfl
  rw [RealValuedLattice.rankDistance, subCardEq, subCardEq]
  linarith [rank_sup_add_rank_inf (evalDistinctEqComapSubmodule f) (evalDistinctEqComapSubmodule g), selIdentityLeRfl f, selIdentityLeRfl g]

theorem relLeCard (f g : M.toSubmoduleSystem.subalgebraEnd) (S : M.Sub ι) :
    RealValuedLattice.rel (S.subInProof_3 f : M.Sub ι) (S.subInProof_3 g) ≤
    Fintype.card ι * rank ((⊤ : M.Sub Unit).subInProof_3 (f - g) : M.Sub Unit) := by
  have hAB : (S.subInProof_3 f : M.Sub ι) ≤ S.subInProof_3 g ⊔ (⊤ : M.Sub ι).subInProof_3 (f - g) := by
    simpa using (SubmoduleSystem.Sub.addBound_11 g (f - g) S).trans (sup_le_sup_left (monotoneLLe _ le_top) _)
  have hC := subEqCard_2 (M := M) (ι := ι) ((⊤ : M.Sub Unit).subInProof_3 (f - g))
  rw [← subIdentity_68] at hC
  rw [RealValuedLattice.rel, subCardEq, subCardEq]
  linarith [rank_sup_add_rank_inf (S.subInProof_3 f : M.Sub ι) (S.subInProof_3 g), powLePowLeftSuccLeSuccLe (sup_le hAB le_sup_left),
    addBound_38 (S.subInProof_3 g : M.Sub ι) ((⊤ : M.Sub ι).subInProof_3 (f - g))]

theorem existsLimSig (f : ℕ → M.toSubmoduleSystem.subalgebraEnd)
    (h : ∀ ε > 0, ∃ N, ∀ m ≥ N, ∀ n ≥ N, rank (Sub.subInProof_3 (f m - f n) (⊤ : M.Sub Unit)) < ε) :
    ∃ g : M.toSubmoduleSystem.subalgebraEnd,
      Tendsto (fun n => rank (Sub.subInProof_3 (f n - g) (⊤ : M.Sub Unit))) atTop (𝓝 0) := by
  obtain ⟨Γ, hΓ⟩ := RealValuedLattice.existsLimSig (fun n => (evalDistinctEqComapSubmodule (f n) : M.Sub (Unit ⊕ Unit))) fun ε hε => by
    obtain ⟨N, hN⟩ := h (ε / 2) (half_pos hε)
    exact ⟨N, fun m hm n hn => by simp only [subMeet]; linarith [hN m hm n hn]⟩
  have hm : rank (⊤ : M.Sub Unit) = M.mass := rfl
  have hd : ∀ n, |M.mass - rank Γ| ≤ RealValuedLattice.rankDistance (L := M.Sub (Unit ⊕ Unit)) (evalDistinctEqComapSubmodule (f n)) Γ :=
    fun n => by simpa [subCardEq, selIdentityLeRfl] using RealValuedLattice.subBound (evalDistinctEqComapSubmodule (f n)) Γ
  have hd' : ∀ n, M.mass - rank (Γ.map (selImpl R Sum.inl) : M.Sub Unit) ≤
      RealValuedLattice.rankDistance (L := M.Sub (Unit ⊕ Unit)) (evalDistinctEqComapSubmodule (f n)) Γ := fun n => by
    have h1 := subBound_7 (selImpl R Sum.inl) (evalDistinctEqComapSubmodule (f n)) Γ
    rw [fromColsEqComapSubmodule, subIdentity_3 le_top] at h1
    linarith
  have e₂ : rank Γ = M.mass := by linarith [abs_nonpos_iff.1 (ge_of_tendsto' hΓ hd)]
  have e₁ : rank (Γ.map (selImpl R Sum.inl) : M.Sub Unit) = M.mass :=
    le_antisymm (powLePowLeftSuccLeSuccLe le_top) (by linarith [ge_of_tendsto' hΓ hd'])
  obtain ⟨g, hg⟩ := inrIff_2 Γ e₁ e₂
  have hSubmoduleSystemIdentity_3 : evalDistinctEqComapSubmodule g = Γ := SubmoduleSystem.Sub.ext fun x => by rw [SubmoduleSystem.comapSubmoduleIffInr, hg]
  exact ⟨g, by simpa [← hSubmoduleSystemIdentity_3, subMeet] using hΓ.div_const 2⟩
end absSubNonpos

end ArithmeticProofFramework.ComplSubsetComplComplUnionTheory
