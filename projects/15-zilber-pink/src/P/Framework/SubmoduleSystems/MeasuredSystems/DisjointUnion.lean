module

public import P.Framework.SubmoduleSystems.MeasuredSystems.ComapSubmodule2

@[expose] public section

open scoped BigOperators
noncomputable section
namespace ArithmeticProofFramework.CompLeftFromRowsTheory
open SubmoduleSystem
universe u
variable {R : Type} [CommRing R] {M N : SubmoduleSystem.{u} R} {ι κ μ : Type} [Fintype ι] [Fintype κ]
  [Fintype μ]

def InrInlCondition_4 (Γ : M.Sub (Unit ⊕ Unit)) (f : M.W →ₗ[R] M.W) : Prop :=
  ∀ x, x ∈ Γ.1 ↔ x (.inr ()) = f (x (.inl ()))

theorem InrInlCondition_4.subEq {Γ Δ : M.Sub (Unit ⊕ Unit)} {f} (h : InrInlCondition_4 Γ f) (h' : InrInlCondition_4 Δ f) :
    Γ = Δ :=
  Sub.ext fun x => (h x).trans (h' x).symm

theorem InrInlCondition_4.heightEqFinrank_4 {Γ : M.Sub (Unit ⊕ Unit)} {f g} (h : InrInlCondition_4 Γ f) (h' : InrInlCondition_4 Γ g) :
    f = g :=
  LinearMap.ext fun w => (h' (Sum.elim (fun _ => w) fun _ => f w)).1 ((h _).2 rfl)

theorem InrInlCondition_4.disjointUnionImpl {Γ : M.Sub (Unit ⊕ Unit)} {f} (h : InrInlCondition_4 Γ f) :
    Γ.map (selImpl R Sum.inl) = ⊤ :=
  Sub.ext fun x => iff_of_true
    (Sub.selIff.2 ⟨Sum.elim x fun _ => f (x ()), (h _).2 rfl, rfl⟩) (by simp)

theorem InrInlCondition_4.derivativeEqHahnSeries {Γ : M.Sub (Unit ⊕ Unit)} {f} (h : InrInlCondition_4 Γ f) :
    Γ ⊓ Sub.comap (selImpl R Sum.inl) ⊥ = ⊥ := by
  refine Sub.ext fun x => ?_
  simp only [Sub.subMatrixEq, Submodule.mem_inf, Sub.comapSubmoduleIff_2, Sub.subEqBot_3, Submodule.mem_bot,
    h x]
  refine ⟨fun ⟨h1, h0⟩ => funext fun u => ?_, fun hx => by simp [hx]⟩
  have : x (.inl ()) = 0 := congrFun h0 ()
  rcases u with ⟨⟩ | ⟨⟩ <;> simp [h1, this]

theorem existsLinearMapProj {Γ : M.Sub (Unit ⊕ Unit)} (total : Γ.map (selImpl R Sum.inl) = ⊤)
    (single : Γ ⊓ Sub.comap (selImpl R Sum.inl) ⊥ = ⊥) : ∃ f, InrInlCondition_4 Γ f := by
  let π : Γ.1 →ₗ[R] M.W := (LinearMap.proj (.inl ())).comp Γ.1.subtype
  have inj : Function.Injective π := by
    refine (injective_iff_map_eq_zero π).2 fun x hx => Subtype.ext ?_
    have : (x : Unit ⊕ Unit → M.W) ∈ (Γ ⊓ Sub.comap (selImpl R Sum.inl) ⊥).1 := by
      simp [funext_iff]
      exact fun _ => hx
    simpa [single] using this
  have surj : Function.Surjective π := fun w => by
    obtain ⟨x, hx, hxw⟩ :=
      Sub.selIff.1 (by simp [total] : (fun _ => w) ∈ (Γ.map (selImpl R Sum.inl)).1)
    exact ⟨⟨x, hx⟩, congrFun hxw ()⟩
  let e := LinearEquiv.ofBijective π ⟨inj, surj⟩
  refine ⟨(LinearMap.proj (.inr ())).comp (Γ.1.subtype.comp e.symm.toLinearMap),
    fun x => ⟨fun hx => ?_, fun hx => ?_⟩⟩
  · have he : e.symm (x (.inl ())) = ⟨x, hx⟩ := e.symm_apply_eq.2 rfl
    simp [he]
  · convert (e.symm (x (.inl ()))).2 using 1
    ext (⟨⟩ | ⟨⟩)
    exacts [(e.apply_symm_apply _).symm, hx]

theorem InrInlCondition_4.eNNRealIdentity {Γ : M.Sub (Unit ⊕ Unit)} {f} (h : InrInlCondition_4 Γ f) (φ : M.Hom N) :
    ∃ g, InrInlCondition_4 (φ.app _ Γ) g := by
  refine existsLinearMapProj ?_ ?_
  · rw [← φ.app_map, h.disjointUnionImpl, Hom.appEqTop]
  · rw [show (⊥ : N.Sub Unit) = φ.app Unit ⊥ from (Hom.appEqBot φ).symm, ← φ.app_comap,
      ← Hom.appIdentity, h.derivativeEqHahnSeries, Hom.appEqBot]

def evalEqZero (Γ : M.Sub (Unit ⊕ Unit)) (a b : μ) : M.Sub μ :=
  Γ.comap (selImpl R (Sum.elim (fun _ => a) fun _ => b))

theorem InrInlCondition_4.iffSub_6 {Γ : M.Sub (Unit ⊕ Unit)} {f} (h : InrInlCondition_4 Γ f) {a b : μ} {x} :
    x ∈ (evalEqZero Γ a b).1 ↔ x b = f (x a) := by
  unfold evalEqZero
  exact Sub.comapSubmoduleIff_2.trans (h _)

theorem appIdentity_50 (φ : M.Hom N) (Γ : M.Sub (Unit ⊕ Unit)) (a b : μ) :
    φ.app μ (evalEqZero Γ a b) = evalEqZero (φ.app _ Γ) a b :=
  φ.app_comap _ _

def subInProof_154 (M : SubmoduleSystem.{u} R) (r : R) : M.Sub (Unit ⊕ Unit) :=
  Sub.comap (selImpl R Sum.inr - r • selImpl R Sum.inl) (⊥ : M.Sub Unit)

theorem algebraMapEnd (r : R) : InrInlCondition_4 (subInProof_154 M r) (algebraMap R (Module.End R M.W) r) := by
  intro x
  rw [subInProof_154, Sub.submoduleSystemIffArithmeticAction, Sub.subEqBot_3, Submodule.mem_bot, arithmeticActionIdentity_8, actIdentity, arithmeticActionIdentity_7,
    arithmeticActionIdentity_7, sub_eq_zero, funext_iff, Module.algebraMap_end_apply]
  exact ⟨fun h => h (), fun h u => by cases u; exact h⟩

theorem appIdentity_39 (φ : M.Hom N) (r : R) : φ.app _ (subInProof_154 M r) = subInProof_154 N r := by
  unfold subInProof_154
  rw [φ.app_comap, Hom.appEqBot]

def subInProof_149 (Γ Δ : M.Sub (Unit ⊕ Unit)) : M.Sub (Unit ⊕ Unit) :=
  (evalEqZero Δ (0 : Fin 3) 1 ⊓ evalEqZero Γ 1 2).map (selImpl R (Sum.elim (fun _ => 0) fun _ => 2))

theorem InrInlCondition_4.mul {Γ Δ : M.Sub (Unit ⊕ Unit)} {f g : Module.End R M.W} (hf : InrInlCondition_4 Γ f)
    (hg : InrInlCondition_4 Δ g) : InrInlCondition_4 (subInProof_149 Γ Δ) (f * g) := by
  intro x
  simp only [subInProof_149, Sub.selIff, Sub.subMatrixEq, Submodule.mem_inf, hg.iffSub_6, hf.iffSub_6]
  constructor
  · rintro ⟨z, ⟨h1, h2⟩, rfl⟩
    simp [h1, h2]
  · refine fun hx => ⟨![x (.inl ()), g (x (.inl ())), x (.inr ())], by simp [hx], ?_⟩
    ext (⟨⟩ | ⟨⟩) <;> simp

theorem appIdentity_38 (φ : M.Hom N) (Γ Δ : M.Sub (Unit ⊕ Unit)) :
    φ.app _ (subInProof_149 Γ Δ) = subInProof_149 (φ.app _ Γ) (φ.app _ Δ) := by
  unfold subInProof_149
  rw [φ.app_map, Hom.appIdentity, appIdentity_50, appIdentity_50]

def subInProof_160 (Γ Δ : M.Sub (Unit ⊕ Unit)) : M.Sub (Unit ⊕ Unit) :=
  (evalEqZero Γ (0 : Fin 3) 1 ⊓ evalEqZero Δ 0 2).map
    (Matrix.fromRows (selImpl R fun _ => 0) (selImpl R (fun _ => 1) + selImpl R fun _ => 2))

theorem InrInlCondition_4.add {Γ Δ : M.Sub (Unit ⊕ Unit)} {f g : Module.End R M.W} (hf : InrInlCondition_4 Γ f)
    (hg : InrInlCondition_4 Δ g) : InrInlCondition_4 (subInProof_160 Γ Δ) (f + g) := by
  intro x
  simp only [subInProof_160, Sub.specIffTop, Sub.subMatrixEq, Submodule.mem_inf, hf.iffSub_6, hg.iffSub_6]
  constructor
  · rintro ⟨z, ⟨h1, h2⟩, rfl⟩
    simp [arithmeticActionEqElim, arithmeticActionIdentity_5, h1, h2]
  · refine fun hx => ⟨![x (.inl ()), f (x (.inl ())), g (x (.inl ()))], by simp, ?_⟩
    ext (⟨⟩ | ⟨⟩) <;> simp [arithmeticActionEqElim, arithmeticActionIdentity_5, hx]

theorem appIdentity_37 (φ : M.Hom N) (Γ Δ : M.Sub (Unit ⊕ Unit)) :
    φ.app _ (subInProof_160 Γ Δ) = subInProof_160 (φ.app _ Γ) (φ.app _ Δ) := by
  unfold subInProof_160
  rw [φ.app_map, Hom.appIdentity, appIdentity_50, appIdentity_50]

def subInProof_128 (G : M.Sub (ι ⊕ κ)) (A : M.Sub ι) : M.Sub κ :=
  (G ⊓ A.comap (selImpl R Sum.inl)).map (selImpl R Sum.inr)
def subInProof_126 (G : M.Sub (ι ⊕ κ)) (B : M.Sub κ) : M.Sub ι :=
  (G ⊓ B.comap (selImpl R Sum.inr)).map (selImpl R Sum.inl)

section
variable {G : M.Sub (ι ⊕ κ)} {F : (ι → M.W) →ₗ[R] (κ → M.W)}
  (hG : ∀ x, x ∈ G.1 ↔ (fun k => x (.inr k)) = F fun i => x (.inl i))
include hG

theorem submoduleSubEq (A : M.Sub ι) : (subInProof_128 G A).1 = A.1.map F := by
  ext y
  simp only [subInProof_128, Sub.selIff, Submodule.mem_map, Sub.subMatrixEq, Submodule.mem_inf,
    Sub.comapSubmoduleIff_2]
  constructor
  · rintro ⟨x, ⟨hx, hA⟩, rfl⟩
    exact ⟨_, hA, ((hG x).1 hx).symm⟩
  · rintro ⟨a, ha, rfl⟩
    exact ⟨Sum.elim a (F a), ⟨(hG _).2 rfl, ha⟩, rfl⟩

theorem comapIdentity_12 (B : M.Sub κ) : (subInProof_126 G B).1 = B.1.comap F := by
  ext x
  simp only [subInProof_126, Sub.selIff, Submodule.mem_comap, Sub.subMatrixEq, Submodule.mem_inf,
    Sub.comapSubmoduleIff_2]
  constructor
  · rintro ⟨z, ⟨hz, hB⟩, rfl⟩
    exact (hG z).1 hz ▸ hB
  · exact fun hx => ⟨Sum.elim x (F x), ⟨(hG _).2 rfl, hx⟩, rfl⟩
end

theorem appIdentity_36 (φ : M.Hom N) (G : M.Sub (ι ⊕ κ)) (A : M.Sub ι) :
    φ.app κ (subInProof_128 G A) = subInProof_128 (φ.app _ G) (φ.app ι A) := by
  unfold subInProof_128
  rw [φ.app_map, Hom.appIdentity, φ.app_comap]

theorem appIdentity_32 (φ : M.Hom N) (G : M.Sub (ι ⊕ κ)) (B : M.Sub κ) :
    φ.app ι (subInProof_126 G B) = subInProof_126 (φ.app _ G) (φ.app κ B) := by
  unfold subInProof_126
  rw [φ.app_map, Hom.appIdentity, φ.app_comap]

def subInProof_119 (ι : Type) [Fintype ι] (Γ : M.Sub (Unit ⊕ Unit)) : M.Sub (ι ⊕ ι) :=
  Finset.univ.inf fun i => evalEqZero Γ (.inl i) (.inr i)

theorem InrInlCondition_4.inrIff_7 {Γ : M.Sub (Unit ⊕ Unit)} {f} (h : InrInlCondition_4 Γ f) (x) :
    x ∈ (subInProof_119 ι Γ).1 ↔ (fun i => x (.inr i)) = f.compLeft ι fun i => x (.inl i) := by
  rw [subInProof_119, Sub.infIdentity, Submodule.mem_finsetInf, funext_iff]
  simp only [Finset.mem_univ, true_implies, h.iffSub_6]
  rfl

theorem appIdentity_27 (φ : M.Hom N) (Γ : M.Sub (Unit ⊕ Unit)) :
    φ.app _ (subInProof_119 ι Γ) = subInProof_119 ι (φ.app _ Γ) := by
  unfold subInProof_119
  rw [Hom.appEqInf]
  simp only [appIdentity_50]

def subInProof_115 (Γ : κ → ι → M.Sub (Unit ⊕ Unit)) : M.Sub (ι ⊕ κ) :=
  (Finset.univ.inf fun p : κ × ι => evalEqZero (Γ p.1 p.2) (Sum.inl p.2 : ι ⊕ κ × ι) (.inr p)).map
    (Matrix.fromRows (selImpl R Sum.inl) (Matrix.fromCols 0 (selImpl R Prod.fst).transpose))

private theorem transposeEqSum (w : κ × ι → M.W) (k : κ) :
    arithmeticAction M.W (selImpl R (Prod.fst : κ × ι → κ)).transpose w k = ∑ i, w (k, i) := by
  classical
  simp [arithmeticActionEqSum, Fintype.sum_prod_type_right, Matrix.transpose_apply, selImpl]

theorem inrIff_8 {Γ : κ → ι → M.Sub (Unit ⊕ Unit)} {f : κ → ι → M.W →ₗ[R] M.W}
    (h : ∀ k i, InrInlCondition_4 (Γ k i) (f k i)) (x) :
    x ∈ (subInProof_115 Γ).1 ↔ ∀ k, x (.inr k) = ∑ i, f k i (x (.inl i)) := by
  have hmem : ∀ z : ι ⊕ κ × ι → M.W, z ∈ (Finset.univ.inf fun p : κ × ι =>
      evalEqZero (Γ p.1 p.2) (Sum.inl p.2 : ι ⊕ κ × ι) (.inr p)).1 ↔
      ∀ p : κ × ι, z (.inr p) = f p.1 p.2 (z (.inl p.2)) := by
    intro z
    simp only [Sub.infIdentity, Submodule.mem_finsetInf, Finset.mem_univ, true_implies]
    exact forall_congr' fun p => (h p.1 p.2).iffSub_6
  have hact : ∀ z : ι ⊕ κ × ι → M.W, arithmeticAction M.W (Matrix.fromRows (selImpl R Sum.inl)
      (Matrix.fromCols 0 (selImpl R Prod.fst).transpose)) z =
      Sum.elim (fun i => z (.inl i)) fun k => ∑ i, z (.inr (k, i)) := by
    intro z
    rw [arithmeticActionEqElim, arithmeticActionIdentity_6, arithmeticActionIdentity_7, arithmeticActionEqZero, zero_add]
    congr 1
    funext k
    exact transposeEqSum _ k
  rw [subInProof_115, Sub.specIffTop]
  simp only [hmem, hact]
  constructor
  · rintro ⟨z, hz, rfl⟩ k
    simp [hz]
  · intro hx
    refine ⟨Sum.elim (fun i => x (.inl i)) fun p => f p.1 p.2 (x (.inl p.2)), fun p => rfl, ?_⟩
    ext (i | k)
    · rfl
    · simp [hx k]

theorem recDistinct {A B : M.Sub Unit} (h : IsCompl A B) :
    ∃ (Γ : M.Sub (Unit ⊕ Unit)) (e : M.W →ₗ[R] M.W),
    InrInlCondition_4 Γ e ∧ ∀ w v, v = e w ↔ (fun _ => v) ∈ A.1 ∧ (fun _ => w - v) ∈ B.1 := by
  let Γ : M.Sub (Unit ⊕ Unit) :=
    A.comap (selImpl R Sum.inr) ⊓ B.comap (selImpl R Sum.inl - selImpl R Sum.inr)
  have mem : ∀ x, x ∈ Γ.1 ↔ x ∘ Sum.inr ∈ A.1 ∧ x ∘ Sum.inl - x ∘ Sum.inr ∈ B.1 := fun x => by
    simp only [Γ, Sub.subMatrixEq, Submodule.mem_inf, Sub.submoduleSystemIffArithmeticAction, arithmeticActionIdentity_8, arithmeticActionIdentity_7]
  have hinf : A.1 ⊓ B.1 = ⊥ := by rw [← Sub.subMatrixEq, h.inf_eq_bot, Sub.subEqBot_3]
  have hsup : A.1 ⊔ B.1 = ⊤ := by rw [← Sub.subMatrixEq_2, h.sup_eq_top, Sub.subEqTop_6]
  have total : Γ.map (selImpl R Sum.inl) = ⊤ := by
    refine Sub.ext fun w => iff_of_true ?_ (by simp)
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 (hsup ▸ Submodule.mem_top : w ∈ A.1 ⊔ B.1)
    exact Sub.selIff.2 ⟨Sum.elim (a + b) a, (mem _).2 ⟨ha, by simpa using hb⟩, rfl⟩
  have single : Γ ⊓ Sub.comap (selImpl R Sum.inl) ⊥ = ⊥ := by
    refine Sub.ext fun x => ?_
    simp only [Sub.subMatrixEq, Submodule.mem_inf, Sub.comapSubmoduleIff_2, mem, Sub.subEqBot_3,
      Submodule.mem_bot]
    refine ⟨fun ⟨⟨ha, hb⟩, h0⟩ => ?_, fun hx => by simp [hx]⟩
    rw [h0, zero_sub, neg_mem_iff] at hb
    have h2 : x ∘ Sum.inr ∈ A.1 ⊓ B.1 := ⟨ha, hb⟩
    rw [hinf, Submodule.mem_bot] at h2
    ext (⟨⟩ | ⟨⟩)
    exacts [congrFun h0 (), congrFun h2 ()]
  obtain ⟨e, he⟩ := existsLinearMapProj total single
  exact ⟨Γ, e, he, fun w v => (he (Sum.elim (fun _ => w) fun _ => v)).symm.trans (mem _)⟩

end ArithmeticProofFramework.CompLeftFromRowsTheory
