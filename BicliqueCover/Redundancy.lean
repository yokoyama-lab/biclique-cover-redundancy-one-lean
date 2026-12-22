import Mathlib

/-!
# 修正ガロア束 `Gm(B)` と冗長パラメータ `R(B)`（大月・平田 2015 の原文どおり）

任意の有限二部グラフ `B = (X, Y, E)` について定義する（左 `α`、右 `β`、辺 `E : α → β → Prop`）。
帰着のグラフ `Edge arc` は `α = Fin n × LT`, `β = Fin n × RT` として後で当てはめる。

原文との対応（大月・平田, IEICE Trans. Inf. & Syst. E98-D(3), 2015）:

* p.498: 二部クリーク `K = (X_K, Y_K, E_K)` を左右の頂点集合の組 `(X_K, Y_K)` で表す（`Pair`）。
* p.498: `K_M(B)` = 極大二部クリークの集合（`IsMaximal`）。
* p.498: `X_i` = `x_i` を中心とする極大な星 `({x_i}, N(x_i))`（`starX`）、`Y_j` も同様（`starY`）。
* p.498: `K_s(B) ≡ K_M(B) ∪ X_s(B) ∪ Y_s(B)`（`InKs`）、`K(B) ≡ K_s(B) ∪ {⊤, ⊥}`（`Node`, `InK`）。
  同じ組は 1 つの要素（`Node.el K` は組 `K` だけで決まる）。
* p.498: 相異なる `K_p, K_q` について `K_p < K_q ⇔ Y_{K_p} ⊆ Y_{K_q} かつ X_{K_p} ⊇ X_{K_q}`、
  `⊤` は最大元、`⊥` は最小元（`Lt`）。
* p.498: `K_p < K_q` で間に `K_r` が無いとき有向辺 `(K_q, K_p)` を置く（`Arc`）。
* p.499: `P(i, j)` = `Gm(B)` で `X_i` から `Y_j` への有向路の集合（`paths`）。
* p.500: `P(i, ∗) = ⋃_j P(i, j)`, `P(∗, j) = ⋃_i P(i, j)`（`pathsFrom`, `pathsTo`）。
* p.500 式 (1)(2): `R_x(B) = max_i (|P(i,∗)| − d_B(x_i))`, `R_y(B) = max_j (|P(∗,j)| − d_B(y_j))`,
  `R(B) = max(R_x(B), R_y(B))`（`Rx`, `Ry`, `R`）。
-/

set_option linter.unusedSectionVars false

open scoped Function

namespace BicliqueCover

namespace Gm

/-! ## 有向路（一般の有向グラフ） -/

section Path

variable {N : Type*}

/-- 頂点の列 `l` が `s` から `t` への有向路である（頂点は `V` に属し、隣り合う頂点は弧 `A` で結ばれる）。
長さ 0 の路 `[s]`（`s = t`）も含む。 -/
def IsPath (V : N → Prop) (A : N → N → Prop) : List N → N → N → Prop
  | [], _, _ => False
  | [u], s, t => u = s ∧ u = t ∧ V u
  | u :: v :: l, s, t => u = s ∧ A u v ∧ IsPath V A (v :: l) v t

/-- 狭義順序 `r` のハッセ図の弧（`u` から `v` へ、`r u v` で間に `V` の要素が無い）。 -/
def Cover (V : N → Prop) (r : N → N → Prop) (u v : N) : Prop :=
  V u ∧ V v ∧ r u v ∧ ¬ ∃ w, V w ∧ r u w ∧ r w v

variable {V : N → Prop} {r : N → N → Prop}

@[simp] lemma isPath_nil (s t : N) : ¬ IsPath V (Cover V r) [] s t := id

@[simp] lemma isPath_singleton (u s t : N) :
    IsPath V (Cover V r) [u] s t ↔ u = s ∧ u = t ∧ V u := Iff.rfl

lemma isPath_cons_cons (u v : N) (l : List N) (s t : N) :
    IsPath V (Cover V r) (u :: v :: l) s t ↔
      u = s ∧ Cover V r u v ∧ IsPath V (Cover V r) (v :: l) v t := Iff.rfl

variable (tr : ∀ a b c, r a b → r b c → r a c)
include tr

/-- 路の始点は終点と等しいか、`r` で手前にある。 -/
lemma IsPath.rel_end : ∀ {l : List N} {s t : N}, IsPath V (Cover V r) l s t → s = t ∨ r s t
  | [], _, _, h => h.elim
  | [_], _, _, h => Or.inl (h.1.symm.trans h.2.1)
  | _ :: _ :: _, _, _, h => by
    obtain ⟨rfl, hc, hp⟩ := h
    rcases IsPath.rel_end hp with rfl | h'
    · exact Or.inr hc.2.2.1
    · exact Or.inr (tr _ _ _ hc.2.2.1 h')

/-- 同じ頂点の間の路は長さ 0 のものだけ。 -/
lemma isPath_self (irr : ∀ a, ¬ r a a) {l : List N} {s : N} :
    IsPath V (Cover V r) l s s ↔ l = [s] ∧ V s := by
  constructor
  · intro h
    match l, h with
    | [_], h => exact ⟨by rw [h.1], h.1 ▸ h.2.2⟩
    | _ :: _ :: _, h =>
      obtain ⟨rfl, hc, hp⟩ := h
      rcases IsPath.rel_end tr hp with rfl | h'
      · exact (irr _ hc.2.2.1).elim
      · exact (irr _ (tr _ _ _ hc.2.2.1 h')).elim
  · rintro ⟨rfl, hs⟩
    exact ⟨rfl, rfl, hs⟩

/-- **区間が反鎖のときの路の全列挙。** `s` と `t`（`r s t`）の間に厳密に挟まる `V` の要素が
互いに比較不能なら、`s` から `t` への路は、挟まる要素が無いとき `[s, t]` だけ、
あるとき各要素 `m` について `[s, m, t]` だけ。 -/
lemma isPath_iff_of_antichain (irr : ∀ a, ¬ r a a) {s t : N} (hs : V s) (ht : V t) (hst : r s t)
    (hanti : ∀ m₁ m₂, V m₁ → V m₂ → r s m₁ → r m₁ t → r s m₂ → r m₂ t → ¬ r m₁ m₂)
    (l : List N) :
    IsPath V (Cover V r) l s t ↔
      (l = [s, t] ∧ ¬ ∃ m, V m ∧ r s m ∧ r m t) ∨ ∃ m, V m ∧ r s m ∧ r m t ∧ l = [s, m, t] := by
  have hne : s ≠ t := fun h => irr _ (h ▸ hst)
  constructor
  · intro h
    match l, h with
    | [_], h => exact (hne (h.1.symm.trans h.2.1)).elim
    | _ :: v :: l', h =>
      obtain ⟨rfl, hc, hp⟩ := h
      rcases IsPath.rel_end tr hp with rfl | hvt
      · obtain ⟨hl, -⟩ := (isPath_self tr irr).1 hp
        exact Or.inl ⟨by rw [hl], hc.2.2.2⟩
      · match l', hp with
        | [], hp => exact (irr _ (hp.2.1 ▸ hvt)).elim
        | w :: l'', hp =>
          obtain ⟨-, hc', hp'⟩ := hp
          rcases IsPath.rel_end tr hp' with rfl | hwt
          · obtain ⟨hl, -⟩ := (isPath_self tr irr).1 hp'
            refine Or.inr ⟨v, hc.2.1, hc.2.2.1, hvt, ?_⟩
            rw [hl]
          · exact (hanti v w hc.2.1 hc'.2.1 hc.2.2.1 hvt
              (tr _ _ _ hc.2.2.1 hc'.2.2.1) hwt hc'.2.2.1).elim
  · rintro (⟨rfl, hno⟩ | ⟨m, hm, hsm, hmt, rfl⟩)
    · exact ⟨rfl, ⟨hs, ht, hst, hno⟩, rfl, rfl, ht⟩
    · refine ⟨rfl, ⟨hs, hm, hsm, ?_⟩, rfl, ⟨hm, ht, hmt, ?_⟩, rfl, rfl, ht⟩
      · rintro ⟨w, hw, hsw, hwm⟩
        exact hanti w m hw hm hsw (tr _ _ _ hwm hmt) hsm hmt hwm
      · rintro ⟨w, hw, hmw, hwt⟩
        exact hanti m w hm hw hsm hmt (tr _ _ _ hsm hmw) hwt hmw

end Path

/-! ## 修正ガロア束 -/

variable {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]

/-- 二部クリーク `K` を左右の頂点集合の組 `(X_K, Y_K)` で表す。 -/
abbrev Pair (α β : Type*) := Finset α × Finset β

variable (E : α → β → Prop) [DecidableRel E]

/-- 二部クリーク: 左右とも空でなく `X_K × Y_K ⊆ E`。 -/
def IsBiclique (K : Pair α β) : Prop :=
  K.1.Nonempty ∧ K.2.Nonempty ∧ ∀ x ∈ K.1, ∀ y ∈ K.2, E x y

/-- 極大二部クリーク（`K_M(B)` の要素）: どの二部クリークにも真に含まれない。 -/
def IsMaximal (K : Pair α β) : Prop :=
  IsBiclique E K ∧ ∀ K' : Pair α β, IsBiclique E K' → K.1 ⊆ K'.1 → K.2 ⊆ K'.2 → K' = K

/-- 星 `X_i = ({x_i}, N(x_i))`。 -/
def starX (x : α) : Pair α β := ({x}, Finset.univ.filter (E x))

/-- 星 `Y_j = (N(y_j), {y_j})`。 -/
def starY (y : β) : Pair α β := (Finset.univ.filter (fun x => E x y), {y})

/-- `K_s(B) = K_M(B) ∪ X_s(B) ∪ Y_s(B)` の要素。 -/
def InKs (K : Pair α β) : Prop :=
  IsMaximal E K ∨ (∃ x, K = starX E x) ∨ ∃ y, K = starY E y

/-- `K(B) = K_s(B) ∪ {⊤, ⊥}` の要素の型（`el K` は組 `K` だけで決まる）。 -/
inductive Node (α β : Type*)
  | top
  | bot
  | el (K : Pair α β)

/-- `K(B)` に属する。 -/
def InK : Node α β → Prop
  | .top => True
  | .bot => True
  | .el K => InKs E K

/-- 原文の順序 `<`: 相異なる `K_p, K_q` について `K_p < K_q ⇔ Y_{K_p} ⊆ Y_{K_q} ∧ X_{K_p} ⊇ X_{K_q}`。
`⊤` は最大元、`⊥` は最小元。 -/
def Lt : Node α β → Node α β → Prop
  | .el K, .el L => K ≠ L ∧ K.2 ⊆ L.2 ∧ L.1 ⊆ K.1
  | .el _, .top => True
  | .bot, .el _ => True
  | .bot, .top => True
  | _, _ => False

/-- `Gm(B)` の有向辺 `(K_q, K_p)`: `K_p < K_q` で、`K_p < K_r < K_q` となる `K_r ∈ K(B)` が無い。 -/
def Arc (u v : Node α β) : Prop :=
  InK E u ∧ InK E v ∧ Lt v u ∧ ¬ ∃ w, InK E w ∧ Lt v w ∧ Lt w u

/-- `P(i, j)`: `Gm(B)` で `X_i` から `Y_j` への有向路の集合。 -/
def paths (x : α) (y : β) : Set (List (Node α β)) :=
  {l | IsPath (InK E) (Arc E) l (.el (starX E x)) (.el (starY E y))}

/-- `|P(i, j)|`。 -/
noncomputable def pathCount (x : α) (y : β) : ℕ := (paths E x y).ncard

/-- `P(i, ∗) = ⋃_j P(i, j)`。 -/
def pathsFrom (x : α) : Set (List (Node α β)) := ⋃ y, paths E x y

/-- `P(∗, j) = ⋃_i P(i, j)`。 -/
def pathsTo (y : β) : Set (List (Node α β)) := ⋃ x, paths E x y

/-- 次数 `d_B(x_i)`。 -/
def degX (x : α) : ℕ := (Finset.univ.filter (E x)).card

/-- 次数 `d_B(y_j)`。 -/
def degY (y : β) : ℕ := (Finset.univ.filter (fun x => E x y)).card

/-- 式 (1): `R_x(B) = max_i (|P(i,∗)| − d_B(x_i))`。 -/
noncomputable def Rx : ℕ := Finset.univ.sup fun x => (pathsFrom E x).ncard - degX E x

/-- 式 (2): `R_y(B) = max_j (|P(∗,j)| − d_B(y_j))`。 -/
noncomputable def Ry : ℕ := Finset.univ.sup fun y => (pathsTo E y).ncard - degY E y

/-- 冗長パラメータ `R(B) = max(R_x(B), R_y(B))`。 -/
noncomputable def R : ℕ := max (Rx E) (Ry E)

/-! ## 一般の性質 -/

variable {E}

/-- 路の向きの狭義順序（`u` から `v` へ下る: `v < u`）。 -/
def Down (u v : Node α β) : Prop := Lt v u

lemma arc_eq_cover : Arc E = Cover (InK E) Down := by
  funext u v
  simp only [Arc, Cover, Down, eq_iff_iff]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨h1, h2, h3, fun ⟨w, hw, h5, h6⟩ => h4 ⟨w, hw, h6, h5⟩⟩
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨h1, h2, h3, fun ⟨w, hw, h5, h6⟩ => h4 ⟨w, hw, h6, h5⟩⟩

lemma lt_irrefl (u : Node α β) : ¬ Lt u u := by
  cases u <;> simp [Lt]

lemma lt_trans : ∀ u v w : Node α β, Lt u v → Lt v w → Lt u w
  | .el K, .el L, .el M, ⟨hKL, h1, h2⟩, ⟨_, h3, h4⟩ => by
    refine ⟨?_, h1.trans h3, h4.trans h2⟩
    rintro rfl
    exact hKL (Prod.ext (Finset.Subset.antisymm h4 h2) (Finset.Subset.antisymm h1 h3))
  | .el _, .el _, .top, _, _ => trivial
  | .bot, .el _, .el _, _, _ => trivial
  | .bot, .el _, .top, _, _ => trivial
  | .top, _, _, h, _ => by cases ‹Node α β› <;> exact h.elim
  | _, .top, _, _, h => by cases ‹Node α β› <;> exact h.elim
  | _, _, .bot, _, h => by cases ‹Node α β› <;> exact h.elim
  | .el _, .bot, _, h, _ => h.elim
  | .bot, .bot, _, h, _ => h.elim

lemma down_irrefl (u : Node α β) : ¬ Down u u := lt_irrefl u

lemma down_trans (u v w : Node α β) : Down u v → Down v w → Down u w :=
  fun h1 h2 => lt_trans _ _ _ h2 h1

lemma mem_starX_fst {x x' : α} : x' ∈ (starX E x).1 ↔ x' = x := Finset.mem_singleton

lemma mem_starX_snd {x : α} {y : β} : y ∈ (starX E x).2 ↔ E x y := by simp [starX]

lemma mem_starY_fst {y : β} {x : α} : x ∈ (starY E y).1 ↔ E x y := by simp [starY]

lemma mem_starY_snd {y y' : β} : y' ∈ (starY E y).2 ↔ y' = y := Finset.mem_singleton

/-- `K(B)` の要素は（`⊤, ⊥` を除き）二部クリークであり、辺のある星は二部クリーク。 -/
lemma isBiclique_starX {x : α} {y : β} (h : E x y) : IsBiclique E (starX E x) :=
  ⟨⟨x, Finset.mem_singleton_self x⟩, ⟨y, mem_starX_snd.2 h⟩, fun x' hx' y' hy' => by
    rw [mem_starX_fst.1 hx']; exact mem_starX_snd.1 hy'⟩

lemma isBiclique_starY {x : α} {y : β} (h : E x y) : IsBiclique E (starY E y) :=
  ⟨⟨x, mem_starY_fst.2 h⟩, ⟨y, Finset.mem_singleton_self y⟩, fun x' hx' y' hy' => by
    rw [mem_starY_snd.1 hy']; exact mem_starY_fst.1 hx'⟩

/-- **原文 Lemma 1 の (⇒)**: 非辺では `P(i, j) = ∅`。 -/
lemma paths_eq_empty {x : α} {y : β} (h : ¬ E x y) : paths E x y = ∅ := by
  ext l
  simp only [paths, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
  intro hp
  rw [arc_eq_cover] at hp
  rcases IsPath.rel_end down_trans hp with he | hlt
  · have : x ∈ (starY E y).1 := by rw [← Node.el.inj he]; exact Finset.mem_singleton_self x
    exact h (mem_starY_fst.1 this)
  · have : y ∈ (starX E x).2 := hlt.2.1 (Finset.mem_singleton_self y)
    exact h (mem_starX_snd.1 this)

/-- 辺 `xy` の両端の星の間に厳密に挟まる `K(B)` の要素（路の内点の候補）。 -/
def Mid (x : α) (y : β) (w : Node α β) : Prop :=
  InK E w ∧ Down (.el (starX E x)) w ∧ Down w (.el (starY E y))

/-- 挟まる要素は、`x, y` を両方含む極大二部クリークで、両側とも 2 頂点以上（星ではない）。 -/
lemma mid_el {x : α} {y : β} (hxy : E x y) {w : Node α β} (hw : Mid (E := E) x y w) :
    ∃ K, w = .el K ∧ IsMaximal E K ∧ x ∈ K.1 ∧ y ∈ K.2 ∧ 2 ≤ K.1.card ∧ 2 ≤ K.2.card := by
  obtain ⟨hK, h1, h2⟩ := hw
  match w, hK, h1, h2 with
  | .top, _, h1, _ => exact h1.elim
  | .bot, _, _, h2 => exact h2.elim
  | .el K, hK, ⟨hne1, hY1, hX1⟩, ⟨hne2, hY2, hX2⟩ =>
    have hx : x ∈ K.1 := hX1 (Finset.mem_singleton_self x)
    have hy : y ∈ K.2 := hY2 (Finset.mem_singleton_self y)
    refine ⟨K, rfl, ?_, hx, hy, ?_⟩
    · rcases hK with hK | ⟨x', rfl⟩ | ⟨y', rfl⟩
      · exact hK
      · exact (hne1 (by rw [mem_starX_fst.1 hx])).elim
      · exact (hne2 (by rw [mem_starY_snd.1 hy])).elim
    · rcases hK with hK | ⟨x', rfl⟩ | ⟨y', rfl⟩
      · -- 片側が 1 頂点の極大二部クリークは星になる
        constructor
        · by_contra hc
          have h1 : K.1 = {x} := Finset.eq_singleton_iff_unique_mem.2
            ⟨hx, fun x' hx' => by
              have := Finset.card_le_one.1 (by omega) x' hx' x hx
              exact this⟩
          exact hne1 (hK.2 (starX E x) (isBiclique_starX hxy) (by rw [h1]; rfl)
            (fun y' hy' => mem_starX_snd.2 (hK.1.2.2 x hx y' hy'))).symm
        · by_contra hc
          have h2 : K.2 = {y} := Finset.eq_singleton_iff_unique_mem.2
            ⟨hy, fun y' hy' => Finset.card_le_one.1 (by omega) y' hy' y hy⟩
          exact hne2 (hK.2 (starY E y) (isBiclique_starY hxy)
            (fun x' hx' => mem_starY_fst.2 (hK.1.2.2 x' hx' y hy)) (by rw [h2]; rfl))
      · exact (hne1 (by rw [mem_starX_fst.1 hx])).elim
      · exact (hne2 (by rw [mem_starY_snd.1 hy])).elim

/-- 逆向き: `x, y` を含む極大二部クリークで、両端の星と異なるものは挟まる要素。 -/
lemma mid_of_maximal {x : α} {y : β} {K : Pair α β} (hK : IsMaximal E K) (hx : x ∈ K.1)
    (hy : y ∈ K.2) (hne1 : K ≠ starX E x) (hne2 : K ≠ starY E y) :
    Mid (E := E) x y (.el K) :=
  ⟨Or.inl hK, ⟨hne1, fun y' hy' => mem_starX_snd.2 (hK.1.2.2 x hx y' hy'),
      fun x' hx' => by rw [mem_starX_fst.1 hx']; exact hx⟩,
    ⟨hne2.symm, fun y' hy' => by rw [mem_starY_snd.1 hy']; exact hy,
      fun x' hx' => mem_starY_fst.2 (hK.1.2.2 x' hx' y hy)⟩⟩

/-- **辺の路の数（一般形）。** 辺 `xy` の両端の星が異なり、その間に挟まる要素が互いに比較不能なら、
`P(i, j)` は `[X_i, Y_j]`（挟まる要素なし）か `{[X_i, M, Y_j] | M は挟まる要素}`。 -/
lemma paths_eq_of_antichain {x : α} {y : β} (hxy : E x y) (hne : starX E x ≠ starY E y)
    (hanti : ∀ m₁ m₂, Mid (E := E) x y m₁ → Mid (E := E) x y m₂ → ¬ Down m₁ m₂) :
    paths E x y =
      {l | (l = [.el (starX E x), .el (starY E y)] ∧ ¬ ∃ m, Mid (E := E) x y m) ∨
        ∃ m, Mid (E := E) x y m ∧ l = [.el (starX E x), m, .el (starY E y)]} := by
  have hst : Down (.el (starX E x) : Node α β) (.el (starY E y)) :=
    ⟨hne.symm, fun y' hy' => by rw [mem_starY_snd.1 hy']; exact mem_starX_snd.2 hxy,
      fun x' hx' => by rw [mem_starX_fst.1 hx']; exact mem_starY_fst.2 hxy⟩
  ext l
  simp only [paths, Set.mem_setOf_eq]
  rw [arc_eq_cover, isPath_iff_of_antichain down_trans down_irrefl (Or.inr (Or.inl ⟨x, rfl⟩))
    (Or.inr (Or.inr ⟨y, rfl⟩)) hst
    (fun m₁ m₂ h1 h2 h3 h4 h5 h6 => hanti m₁ m₂ ⟨h1, h3, h4⟩ ⟨h2, h5, h6⟩)]
  simp only [Mid]
  constructor
  · rintro (⟨h, hno⟩ | ⟨m, hm, h1, h2, h⟩)
    · exact Or.inl ⟨h, fun ⟨m, hm, h1, h2⟩ => hno ⟨m, hm, h1, h2⟩⟩
    · exact Or.inr ⟨m, ⟨hm, h1, h2⟩, h⟩
  · rintro (⟨h, hno⟩ | ⟨m, ⟨hm, h1, h2⟩, h⟩)
    · exact Or.inl ⟨h, fun ⟨m, hm, h1, h2⟩ => hno ⟨m, hm, h1, h2⟩⟩
    · exact Or.inr ⟨m, hm, h1, h2, h⟩


/-- `Node` は有限（`Option (Option (Pair α β))` から全射）。 -/
def Node.ofOpt : Option (Option (Pair α β)) → Node α β
  | none => .top
  | some none => .bot
  | some (some K) => .el K

instance : Finite (Node α β) :=
  Finite.of_surjective Node.ofOpt (by
    intro u
    cases u with
    | top => exact ⟨none, rfl⟩
    | bot => exact ⟨some none, rfl⟩
    | el K => exact ⟨some (some K), rfl⟩)

/-- 両端の星が一致する辺（孤立辺）では、路は長さ 0 のもの 1 本だけ。 -/
lemma paths_eq_of_star_eq {x : α} {y : β} (h : starX E x = starY E y) :
    paths E x y = {[.el (starX E x)]} := by
  ext l
  simp only [paths, Set.mem_setOf_eq, Set.mem_singleton_iff, arc_eq_cover]
  rw [← h, isPath_self down_trans down_irrefl]
  exact ⟨fun h' => h'.1, fun h' => ⟨h', Or.inr (Or.inl ⟨x, rfl⟩)⟩⟩

/-- **辺の路の数（個数の形・挟まる要素あり）。** 挟まる要素が反鎖なら、`|P(i, j)|` は挟まる要素の個数。 -/
lemma pathCount_of_antichain {x : α} {y : β} (hxy : E x y) (hne : starX E x ≠ starY E y)
    (hanti : ∀ m₁ m₂, Mid (E := E) x y m₁ → Mid (E := E) x y m₂ → ¬ Down m₁ m₂)
    (h : ∃ m, Mid (E := E) x y m) :
    pathCount E x y = {m | Mid (E := E) x y m}.ncard := by
  rw [pathCount, paths_eq_of_antichain hxy hne hanti]
  have : {l : List (Node α β) | (l = [.el (starX E x), .el (starY E y)] ∧
      ¬ ∃ m, Mid (E := E) x y m) ∨
      ∃ m, Mid (E := E) x y m ∧ l = [.el (starX E x), m, .el (starY E y)]} =
      (fun m => [.el (starX E x), m, .el (starY E y)]) '' {m | Mid (E := E) x y m} := by
    ext l
    simp only [Set.mem_setOf_eq, Set.mem_image]
    constructor
    · rintro (⟨-, hno⟩ | ⟨m, hm, rfl⟩)
      · exact (hno h).elim
      · exact ⟨m, hm, rfl⟩
    · rintro ⟨m, hm, rfl⟩
      exact Or.inr ⟨m, hm, rfl⟩
  rw [this, Set.ncard_image_of_injective]
  intro m m' hmm
  simpa using hmm

/-- **辺の路の数（挟まる要素なし）。** 直接の弧 `X_i → Y_j` の 1 本だけ。 -/
lemma pathCount_of_no_mid {x : α} {y : β} (hxy : E x y) (hne : starX E x ≠ starY E y)
    (h : ¬ ∃ m, Mid (E := E) x y m) : pathCount E x y = 1 := by
  have hanti : ∀ m₁ m₂, Mid (E := E) x y m₁ → Mid (E := E) x y m₂ → ¬ Down m₁ m₂ :=
    fun m₁ _ h1 _ => (h ⟨m₁, h1⟩).elim
  rw [pathCount, paths_eq_of_antichain hxy hne hanti]
  have : {l : List (Node α β) | (l = [.el (starX E x), .el (starY E y)] ∧
      ¬ ∃ m, Mid (E := E) x y m) ∨
      ∃ m, Mid (E := E) x y m ∧ l = [.el (starX E x), m, .el (starY E y)]} =
      {[.el (starX E x), .el (starY E y)]} := by
    ext l
    simp only [Set.mem_setOf_eq, Set.mem_singleton_iff]
    constructor
    · rintro (⟨rfl, -⟩ | ⟨m, hm, -⟩)
      · rfl
      · exact (h ⟨m, hm⟩).elim
    · rintro rfl
      exact Or.inl ⟨rfl, h⟩
  rw [this, Set.ncard_singleton]

/-- 挟まる要素が反鎖なら `P(i, j)` は有限。 -/
lemma paths_finite_of_antichain {x : α} {y : β} (hxy : E x y) (hne : starX E x ≠ starY E y)
    (hanti : ∀ m₁ m₂, Mid (E := E) x y m₁ → Mid (E := E) x y m₂ → ¬ Down m₁ m₂) :
    (paths E x y).Finite := by
  rw [paths_eq_of_antichain hxy hne hanti]
  refine ((Set.finite_singleton [.el (starX E x), .el (starY E y)]).union
    ((Set.finite_univ (α := Node α β)).image
      (fun m => [.el (starX E x), m, .el (starY E y)]))).subset ?_
  rintro l (⟨rfl, -⟩ | ⟨m, -, rfl⟩)
  · exact Or.inl rfl
  · exact Or.inr ⟨m, trivial, rfl⟩

/-- 路の集合は互いに素（終点の星 `Y_j` が `j` を決める）。 -/
lemma paths_disjoint_right (x : α) : Pairwise (Disjoint on fun y => paths E x y) := by
  intro y y' hne
  rw [Function.onFun, Set.disjoint_left]
  intro l h h'
  simp only [paths, Set.mem_setOf_eq, arc_eq_cover] at h h'
  -- 路の最後の要素
  have key : ∀ {l : List (Node α β)} {s t}, IsPath (InK E) (Cover (InK E) Down) l s t →
      l.getLast? = some t := by
    intro l
    induction l with
    | nil => intro s t h; exact h.elim
    | cons u l ih =>
      intro s t h
      match l, h with
      | [], h => simp [h.2.1]
      | v :: l', h =>
        have := ih h.2.2
        simpa [List.getLast?_cons_cons] using this
  have := (key h).symm.trans (key h')
  simp only [Option.some.injEq, Node.el.injEq] at this
  have h2 := congrArg Prod.snd this
  simp only [starY, Finset.singleton_inj] at h2
  exact hne h2

lemma paths_disjoint_left (y : β) : Pairwise (Disjoint on fun x => paths E x y) := by
  intro x x' hne
  rw [Function.onFun, Set.disjoint_left]
  intro l h h'
  simp only [paths, Set.mem_setOf_eq] at h h'
  have head : ∀ {l : List (Node α β)} {s t}, IsPath (InK E) (Arc E) l s t → l.head? = some s := by
    intro l s t h
    match l, h with
    | [_], h => simp [h.1]
    | _ :: _ :: _, h => simp [h.1]
  have := (head h).symm.trans (head h')
  simp only [Option.some.injEq, Node.el.injEq] at this
  have h1 := congrArg Prod.fst this
  simp only [starX, Finset.singleton_inj] at h1
  exact hne h1

/-- `|P(i, ∗)| = Σ_j |P(i, j)|`（各 `P(i, j)` が有限のとき）。 -/
lemma ncard_pathsFrom (x : α) (hfin : ∀ y, (paths E x y).Finite) :
    (pathsFrom E x).ncard = ∑ y, pathCount E x y := by
  rw [pathsFrom, Set.ncard_iUnion_of_finite hfin (paths_disjoint_right x),
    finsum_eq_sum_of_fintype]
  rfl

/-- `|P(∗, j)| = Σ_i |P(i, j)|`（各 `P(i, j)` が有限のとき）。 -/
lemma ncard_pathsTo (y : β) (hfin : ∀ x, (paths E x y).Finite) :
    (pathsTo E y).ncard = ∑ x, pathCount E x y := by
  rw [pathsTo, Set.ncard_iUnion_of_finite hfin (paths_disjoint_left y),
    finsum_eq_sum_of_fintype]
  rfl

end Gm

end BicliqueCover
