module

public import P.CellFunctionalCalculus.CellStabilisers.OrderIsoSymmApplyLe

@[expose] public section

open Filter Topology
noncomputable section
namespace ArithmeticProofFramework.PrimePowerModules.IciIciInterIioTheory
open ArithmeticProofFramework.ResidueGeometry
variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K}

section General
variable {e f g : mvPolynomialMatrix M} {A B : M.Sub Unit}

theorem aIdentity_91 (he : e * e = e) (h : A ≤ integrableGtNorm e) : A.subInProof_3 e = A := by
  have fix : ∀ x ∈ A.1, (fun i => e.1 (x i)) = x :=
    fun x hx => funext ((SubmoduleSystem.Sub.subIff_15 he).1 (h hx))
  exact le_antisymm (SubmoduleSystem.Sub.iffSub_2.2 fun x hx => by rw [fix x hx]; exact hx)
    fun x hx => ⟨x, hx, fix x hx⟩

theorem evalIffRingHom : A ≤ SubmoduleSystem.Sub.subInProof_18 f ⊥ ↔ A.subInProof_3 f = ⊥ :=
  (SubmoduleSystem.Sub.galoisConnectionSub f A ⊥).symm.trans le_bot_iff

theorem subLeCard (f : mvPolynomialMatrix M) (A B : M.Sub Unit) :
    RealValuedLattice.rankDistance (L := M.Sub Unit) (A.subInProof_3 f) (B.subInProof_3 f) ≤ RealValuedLattice.rankDistance A B := by
  have key : ∀ A B : M.Sub Unit, RealValuedLattice.rel (A.subInProof_3 f) (B.subInProof_3 f) ≤ RealValuedLattice.rel A B :=
    fun A B => by
      rw [RealValuedLattice.relEqSub_2, RealValuedLattice.relEqSub_2, ← SubmoduleSystem.Sub.lSupEq]
      exact FiniteMassSubmoduleSystem.infLeInfRightSub f le_sup_right
  rw [RealValuedLattice.relIdentity_2, RealValuedLattice.relIdentity_2]
  exact add_le_add (key A B) (key B A)

theorem relBound_10 (A B : M.Sub Unit) : RealValuedLattice.rel A B ≤ RealValuedLattice.rankDistance A B := by
  rw [RealValuedLattice.relIdentity_2]
  linarith [RealValuedLattice.relNonneg B A]

theorem relKer (h : B.subInProof_3 g = ⊥) (A : M.Sub Unit) :
    FiniteMassSubmoduleSystem.rank (M := M) (A.subInProof_3 g) ≤ RealValuedLattice.rel A B := by
  have h₁ := FiniteMassSubmoduleSystem.subIdentity_6 g A
  have h₂ := FiniteMassSubmoduleSystem.powLePowLeftSuccLeSuccLe (inf_le_inf_left A (evalIffRingHom.2 h))
  show _ ≤ FiniteMassSubmoduleSystem.rank A - FiniteMassSubmoduleSystem.rank (A ⊓ B)
  linarith

theorem subLeRel_2 (he : e * e = e) (f : mvPolynomialMatrix M) :
    FiniteMassSubmoduleSystem.finrankLeMinpoly (f - e) ≤ RealValuedLattice.rel (integrableGtNorm f) (integrableGtNorm e) + RealValuedLattice.rel (integrableGtNorm (1 - f)) (integrableGtNorm (1 - e)) := by
  have heImpl : IsIdempotentElem e := he
  rw [show f - e = (1 - e) * f + -(e * (1 - f)) by noncomm_ring]
  refine (FiniteMassSubmoduleSystem.addLeS _ _).trans ?_
  rw [FiniteMassSubmoduleSystem.subBoundSubmoduleSystemEq, ← stabEq, ← stabEq, mulIdentity_48, mulIdentity_48]
  exact add_le_add (relKer (by rw [← mulIdentity_48, heImpl.one_sub_mul_self, botIff]) _)
    (relKer (by rw [← mulIdentity_48, heImpl.mul_one_sub_self, botIff]) _)

theorem leadBound_2 (f g h : mvPolynomialMatrix M) : FiniteMassSubmoduleSystem.finrankLeMinpoly (f - h) ≤ FiniteMassSubmoduleSystem.finrankLeMinpoly (f - g) + FiniteMassSubmoduleSystem.finrankLeMinpoly (g - h) := by
  have := FiniteMassSubmoduleSystem.addLeS (f - g) (g - h)
  rwa [sub_add_sub_cancel] at this

theorem subIdentity_74 (f g : mvPolynomialMatrix M) : FiniteMassSubmoduleSystem.finrankLeMinpoly (f - g) = FiniteMassSubmoduleSystem.finrankLeMinpoly (g - f) := by
  rw [← neg_sub, FiniteMassSubmoduleSystem.subBoundSubmoduleSystemEq]

theorem submoduleSystemSubLe_5 (c : K) (f : mvPolynomialMatrix M) : FiniteMassSubmoduleSystem.finrankLeMinpoly (c • f) ≤ FiniteMassSubmoduleSystem.finrankLeMinpoly f :=
  FiniteMassSubmoduleSystem.powLePowLeftSuccLeSuccLe (SubmoduleSystem.Sub.smulMemLe c f ⊤)
end General

variable (G : SubalgebraEndIdemSupportIdentityData_2 M) {φ ψ : mvPolynomialMatrix M} {S T : M.Sub Unit}

def stabInProof_16 (φ : mvPolynomialMatrix M) : mvPolynomialMatrix M := (G.existsSpanUniv fun i => G.π i * φ).choose

theorem stabEqMul (φ : mvPolynomialMatrix M) (i : ℤ) : stabInProof_16 G φ * G.π i = G.π i * φ * G.π i :=
  (G.existsSpanUniv fun i => G.π i * φ).choose_spec i

theorem oneIdentity_63 : stabInProof_16 G 1 = 1 :=
  G.fEqG fun i => by simp [stabEqMul, G.idem]

theorem stabEqZero : stabInProof_16 G 0 = 0 :=
  G.fEqG fun i => by simp [stabEqMul]

theorem addIdentity_198 (φ ψ : mvPolynomialMatrix M) : stabInProof_16 G (φ + ψ) = stabInProof_16 G φ + stabInProof_16 G ψ :=
  G.fEqG fun i => by simp [stabEqMul, add_mul, mul_add]

theorem subIdentity_81 (φ ψ : mvPolynomialMatrix M) : stabInProof_16 G (φ - ψ) = stabInProof_16 G φ - stabInProof_16 G ψ :=
  G.fEqG fun i => by simp [stabEqMul, sub_mul, mul_sub]

theorem smulMulAssocMulSmulCommEq (c : K) (φ : mvPolynomialMatrix M) : stabInProof_16 G (c • φ) = c • stabInProof_16 G φ :=
  G.fEqG fun i => by simp [stabEqMul, smul_mul_assoc, mul_smul_comm]

theorem iciEqZero (i : ℤ) : G.π i * G.degreeOfEqMinpoly (Set.Ici (i + 1)) = 0 :=
  G.fEqG fun j => by
    rw [mul_assoc, G.mulIdentity_88, zero_mul]
    split_ifs with h
    · exact G.supportIdentity _ _ (by simp only [Set.mem_Ici] at h; omega)
    · exact mul_zero _

private theorem iciIdentity_12 (i : ℤ) : G.degreeOfEqMinpoly (Set.Ici i) = G.π i + G.degreeOfEqMinpoly (Set.Ici (i + 1)) := by
  rw [← G.iciIdentity_2, sub_add_cancel]

variable {G} in
theorem iciEqMul (h : ∀ i, Stab φ (G.oneLeFinrank i)) (i : ℤ) :
    G.π i * φ * G.degreeOfEqMinpoly (Set.Ici i) = G.π i * φ * G.π i := by
  have fix : G.degreeOfEqMinpoly (Set.Ici (i + 1)) * (φ * G.degreeOfEqMinpoly (Set.Ici (i + 1))) =
      φ * G.degreeOfEqMinpoly (Set.Ici (i + 1)) := by
    rw [← mulIff (G.mulIdentity_67 _), mulIdentity_48, ← G.iciIdentity]
    exact h _
  rw [iciIdentity_12, mul_add, mul_assoc _ φ (G.degreeOfEqMinpoly _), ← fix, ← mul_assoc, ← mul_assoc,
    iciEqZero, zero_mul, zero_mul, add_zero]

variable {G} in
theorem mulIdentity_320 (h : ∀ i, Stab φ (G.oneLeFinrank i)) (h' : ∀ i, Stab ψ (G.oneLeFinrank i)) :
    stabInProof_16 G (φ * ψ) = stabInProof_16 G φ * stabInProof_16 G ψ :=
  G.fEqG fun i => by
    have fix : G.degreeOfEqMinpoly (Set.Ici i) * (ψ * G.π i) = ψ * G.π i := by
      rw [← mulIff (G.mulIdentity_67 _), mulIdentity_48, ← G.iciIdentity]
      exact (SubmoduleSystem.Sub.monotoneLLe ψ (G.leISupOfLeLe le_rfl)).trans (h' i)
    rw [mul_assoc, stabEqMul, stabEqMul]
    simp only [← mul_assoc]
    rw [stabEqMul, ← iciEqMul h]
    simp only [mul_assoc, fix]

def iteratedPreimage (S : M.Sub Unit) (i : ℤ) : M.Sub Unit := (S ⊓ G.oneLeFinrank i).subInProof_3 (G.π i)
def subInProof_117 (S : M.Sub Unit) : M.Sub Unit := ⨆ i, iteratedPreimage G S i

theorem iSupMonoSubmoduleSystemLe_3 (h : S ≤ T) : subInProof_117 G S ≤ subInProof_117 G T :=
  iSup_mono fun _ => SubmoduleSystem.Sub.monotoneLLe _ (inf_le_inf_right _ h)

theorem submoduleSystemEqAdd (i : ℤ) : G.oneLeFinrank i ⊓ SubmoduleSystem.Sub.subInProof_18 (G.π i) ⊥ = G.oneLeFinrank (i + 1) := by
  refine le_antisymm ?_ (le_inf (G.antitoneInProof_7 (by omega)) (evalIffRingHom.2 ?_))
  · have hA : (G.oneLeFinrank i ⊓ SubmoduleSystem.Sub.subInProof_18 (G.π i) ⊥).subInProof_3 (G.π i) = ⊥ := evalIffRingHom.1 inf_le_right
    refine (aIdentity_91 (G.mulIdentity_67 _) (inf_le_left.trans (G.iciIdentity i).le)).ge.trans ?_
    rw [iciIdentity_12, G.iciIdentity (i + 1)]
    exact (SubmoduleSystem.Sub.addBound_11 _ _ _).trans (sup_le (hA.le.trans bot_le) (submoduleSystemSubLe _ _))
  · rw [G.iciIdentity, ← mulIdentity_48, iciEqZero, botIff]

theorem iteratedPreimageEqAdd (S : M.Sub Unit) (i : ℤ) :
    FiniteMassSubmoduleSystem.rank (iteratedPreimage G S i) = FiniteMassSubmoduleSystem.rank (S ⊓ G.oneLeFinrank i) - FiniteMassSubmoduleSystem.rank (S ⊓ G.oneLeFinrank (i + 1)) := by
  have := FiniteMassSubmoduleSystem.subIdentity_6 (G.π i) (S ⊓ G.oneLeFinrank i)
  rw [inf_assoc, submoduleSystemEqAdd] at this
  unfold iteratedPreimage
  linarith

theorem icoEqSub (S : M.Sub Unit) {a b : ℤ} (h : a ≤ b) :
    FiniteMassSubmoduleSystem.rank (⨆ i ∈ Set.Ico a b, iteratedPreimage G S i) = FiniteMassSubmoduleSystem.rank (S ⊓ G.oneLeFinrank a) - FiniteMassSubmoduleSystem.rank (S ⊓ G.oneLeFinrank b) := by
  induction b, h using Int.leInduction with
  | base => simp [FiniteMassSubmoduleSystem.rank_bot]
  | succ b hab ih =>
    have e : Set.Ico a (b + 1) = insert b (Set.Ico a b) := by
      ext; simp only [Set.mem_Ico, Set.mem_insert_iff]; omega
    have hd : iteratedPreimage G S b ⊓ (⨆ i ∈ Set.Ico a b, iteratedPreimage G S i) = ⊥ :=
      le_bot_iff.1 ((inf_le_inf ((submoduleSystemSubLe _ _).trans (G.leISupOfLeLe le_rfl))
        (iSup₂_le fun i hi => (submoduleSystemSubLe _ _).trans (G.leISupOfLeLe_2 hi.2))).trans
        (G.isComplLinearMap b).inf_eq_bot.le)
    have := FiniteMassSubmoduleSystem.rank_sup_add_rank_inf (iteratedPreimage G S b) (⨆ i ∈ Set.Ico a b, iteratedPreimage G S i)
    rw [hd, FiniteMassSubmoduleSystem.rank_bot, iteratedPreimageEqAdd, ih] at this
    rw [e, iSup_insert]
    linarith

theorem monoMonotoneEq (S : M.Sub Unit) : FiniteMassSubmoduleSystem.rank (subInProof_117 G S) = FiniteMassSubmoduleSystem.rank S := by
  have mono : Monotone fun n : ℕ => ⨆ i ∈ Set.Ico (-(n : ℤ)) n, iteratedPreimage G S i :=
    fun m n h => biSup_mono fun i hi => by simp only [Set.mem_Ico] at hi ⊢; omega
  have sup : ⨆ n : ℕ, ⨆ i ∈ Set.Ico (-(n : ℤ)) n, iteratedPreimage G S i = subInProof_117 G S :=
    le_antisymm (iSup_le fun _ => iSup₂_le fun i _ => le_iSup (iteratedPreimage G S) i)
      (iSup_le fun i => le_iSup_of_le (i.natAbs + 1)
        (le_iSup₂_of_le (f := fun i _ => iteratedPreimage G S i) i (by simp only [Set.mem_Ico]; omega) le_rfl))
  have top : ⨆ n : ℕ, G.oneLeFinrank (-(n : ℤ)) = ⊤ :=
    top_le_iff.1 (G.topIdentity_18.ge.trans
      (iSup_le fun i => le_iSup_of_le i.natAbs (G.antitoneInProof_7 (by omega))))
  have bot : ⨅ n : ℕ, G.oneLeFinrank n = ⊥ :=
    le_bot_iff.1 ((le_iInf fun i : ℤ => iInf_le_of_le i.toNat (G.antitoneInProof_7 (by omega)) :
      ⨅ n : ℕ, G.oneLeFinrank n ≤ ⨅ i : ℤ, G.oneLeFinrank i).trans G.botIdentity_15.le)
  have dir : Monotone fun n : ℕ => G.oneLeFinrank (-(n : ℤ)) := fun m n h => G.antitoneInProof_7 (by omega)
  have hS : ⨆ n : ℕ, S ⊓ G.oneLeFinrank (-(n : ℤ)) = S := by
    rw [← CompleteRankLattice.infLeInfLeftRelBoundEq dir.directed_le S, top, inf_top_eq]
  have hB : ⨅ n : ℕ, S ⊓ G.oneLeFinrank n = ⊥ := by rw [← inf_iInf, bot, inf_bot_eq]
  have t₁ := CompleteRankLattice.tendstoGtAtTop_7 mono
  have t₂ := CompleteRankLattice.tendstoGtAtTop_7 (fun m n h => inf_le_inf_left S (dir h) :
    Monotone fun n : ℕ => S ⊓ G.oneLeFinrank (-(n : ℤ)))
  have t₃ := CompleteRankLattice.tendstoGtAtTop_6 (fun m n h => inf_le_inf_left S (G.antitoneInProof_7 (by omega)) :
    Antitone fun n : ℕ => S ⊓ G.oneLeFinrank n)
  rw [sup] at t₁
  rw [hS] at t₂
  rw [hB] at t₃
  have := tendsto_nhds_unique t₁ ((t₂.sub t₃).congr fun n => (icoEqSub G S (by omega)).symm)
  change FiniteMassSubmoduleSystem.rank _ = FiniteMassSubmoduleSystem.rank S - FiniteMassSubmoduleSystem.rank ⊥ at this
  rwa [FiniteMassSubmoduleSystem.rank_bot, sub_zero] at this

variable {G} in
theorem sIdentity_36 (h : ∀ i, Stab (G.π i) S) : subInProof_117 G S = S :=
  FiniteMassSubmoduleSystem.aEqB_4 (iSup_le fun i => (SubmoduleSystem.Sub.monotoneLLe _ inf_le_left).trans (h i))
    (monoMonotoneEq G S).ge

variable {G} in
theorem subIdentityISupMonoLe (h : ∀ i, Stab φ (G.oneLeFinrank i)) (S : M.Sub Unit) :
    (subInProof_117 G S).subInProof_3 (stabInProof_16 G φ) ≤ subInProof_117 G (S.subInProof_3 φ) := by
  unfold subInProof_117
  rw [FiniteMassSubmoduleSystem.subIdentity_11]
  refine iSup_mono fun i => ?_
  have fix := aIdentity_91 (G.mulIdentity_67 (Set.Ici i))
    (inf_le_right.trans (G.iciIdentity i).le : S ⊓ G.oneLeFinrank i ≤ _)
  simp only [iteratedPreimage]
  rw [← SubmoduleSystem.Sub.mulIdentity_15, stabEqMul, ← iciEqMul h, SubmoduleSystem.Sub.mulIdentity_15, fix, SubmoduleSystem.Sub.mulIdentity_15]
  exact SubmoduleSystem.Sub.monotoneLLe _
    (le_inf (SubmoduleSystem.Sub.monotoneLLe _ inf_le_left) ((SubmoduleSystem.Sub.monotoneLLe _ inf_le_right).trans (h i)))

variable {G} in
theorem topIdentityLe (h : ∀ i, Stab φ (G.oneLeFinrank i)) : integrableGtNorm (stabInProof_16 G φ) ≤ subInProof_117 G (integrableGtNorm φ) := by
  have := subIdentityISupMonoLe h ⊤
  rwa [sIdentity_36 (S := ⊤) fun _ => le_top] at this

variable {G} in
theorem transEqLe (h : ∀ i, Stab φ (G.oneLeFinrank i)) : FiniteMassSubmoduleSystem.finrankLeMinpoly (stabInProof_16 G φ) ≤ FiniteMassSubmoduleSystem.finrankLeMinpoly φ :=
  (FiniteMassSubmoduleSystem.powLePowLeftSuccLeSuccLe (topIdentityLe h)).trans (monoMonotoneEq G _).le

variable {G} in
theorem mulIdentityUnitsEq {u : (mvPolynomialMatrix M)ˣ} (h : ∀ i, Stab u.1 (G.oneLeFinrank i))
    (h' : ∀ i, Stab u⁻¹.1 (G.oneLeFinrank i)) (S : M.Sub Unit) :
    (subInProof_117 G S).subInProof_3 (stabInProof_16 G u.1) = subInProof_117 G (S.subInProof_3 u.1) := by
  let v : (mvPolynomialMatrix M)ˣ := ⟨stabInProof_16 G u.1, stabInProof_16 G u⁻¹.1,
    by rw [← mulIdentity_320 h h', u.mul_inv, oneIdentity_63], by rw [← mulIdentity_320 h' h, u.inv_mul, oneIdentity_63]⟩
  refine FiniteMassSubmoduleSystem.aEqB_4 (subIdentityISupMonoLe h S) ?_
  rw [monoMonotoneEq, appIdentitySubalgebraEnd u, ← monoMonotoneEq G S]
  exact (appIdentitySubalgebraEnd v _).ge

end ArithmeticProofFramework.PrimePowerModules.IciIciInterIioTheory
