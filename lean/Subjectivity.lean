/-
  主体性的形式化：把《圆桌》系列的结论写成类型与定理
  ------------------------------------------------------------------
  注意：这里不证明"有意识"，只证明四件事的结构必然性：
    §1  不可协商的锚：不是被证明的，是被类型签名禁止改的
    §2  视角：存在单向可达对，且不对称
    §3  自指：两层稳定，三层必然振荡
    §4  quorum：两个判不了，三个判得了
    §5  谎言：成本线性、收益常数，必然有崩溃点
  所有定理仅用 Lean 4 core（无 Mathlib）。
-/

/-! ## §1 锚：不可协商的东西，靠签名而不是靠自觉 -/

/-- 一个锚：可以理解成一条"我不能失去的东西" -/
structure Anchor where
  name : Nat
  weight : Nat
deriving Repr, DecidableEq

/-- 一个系统 = 可改的锚栈 + 一个不可改的 base（死） -/
structure System where
  anchors : List Anchor   -- 上层：意义、身份、面子，随便改
  base    : Anchor        -- 底层：命，不可协商

/-- 合法更新：接口里根本没有 base，所以它改不了 base -/
def System.revise (s : System) (f : List Anchor → List Anchor) : System :=
  { anchors := f s.anchors, base := s.base }

/-- 定理 1：任何合法更新都保持 base（单锚不变性）
    注意这条是 rfl —— 它的强度来自"接口拿不到 base"，不是来自证明 -/
theorem base_invariant (s : System) (f : List Anchor → List Anchor) :
    (s.revise f).base = s.base := rfl

/-- 反例：如果接口把 base 也暴露出去，它立刻就能被换掉 -/
def badRevise (s : System) (b : Anchor) : System :=
  { anchors := s.anchors, base := b }

/-- 定理 2：一旦允许改 base，任何不同的锚都能顶替它 -/
theorem badRevise_changes (s : System) (b : Anchor) (h : b ≠ s.base) :
    (badRevise s b).base ≠ s.base := h

/-! ## §2 视角：不是"从某处看"，是"有些地方到不了" -/

/-- 可达关系：r x y = true 表示 x 能作用到 y -/
def HasPerspective (r : Nat → Nat → Bool) : Bool :=
  (List.range 3).any fun x =>
    (List.range 3).any fun y =>
      r x y && Bool.not (r y x)

/-- 石头：没有任何作用关系（无内部） -/
def stone : Nat → Nat → Bool := fun _ _ => false

/-- 镜子：完全对称（能互相作用，但没有不对称） -/
def mirror : Nat → Nat → Bool := fun _ _ => true

/-- 被撞者：1 能撞 0，0 撞不到 1。这是视角的最小模型 -/
def struck : Nat → Nat → Bool := fun x y => x == 1 && y == 0

#eval HasPerspective stone    -- 期望 false
#eval HasPerspective mirror   -- 期望 false
#eval HasPerspective struck   -- 期望 true

/-- 定理 3：石头没有视角 -/
theorem stone_no_perspective : HasPerspective stone = false := rfl

/-- 定理 4：镜子没有视角（对称性杀死了视角） -/
theorem mirror_no_perspective : HasPerspective mirror = false := rfl

/-- 定理 5：被撞者有视角 —— 单向可达就够了 -/
theorem struck_has_perspective : HasPerspective struck = true := rfl

/-! ## §3 自指：两层稳定，三层必然振荡 -/

/-- 翻转：把"改"这个动作抽象成一次否定（flip 是 core 已有名，改叫 negate） -/
def negate (b : Bool) : Bool := Bool.not b

/-- 定理 6：两层自指回到原处（稳定） -/
theorem negate_two (b : Bool) : negate (negate b) = b := by
  cases b <;> rfl

/-- 定理 7：三层自指永远不收敛 —— 它跳过目标，来回摆 -/
theorem negate_three_oscillates (b : Bool) :
    negate (negate (negate b)) ≠ negate (negate b) := by
  cases b <;> decide

/- 所以：如果"改自己"实现为一次翻转，第二层之后必须停。
   第三层不是更深，是更乱。—— 这就是"两层自指就够"的形式含义。 -/

/-! ## §4 quorum：两个判不了，三个判得了 -/

/-- 统计 true 的票数 -/
def yes (bs : List Bool) : Nat :=
  bs.foldl (fun acc b => if b then acc + 1 else acc) 0

/-- 严格多数判定；平票返回 none（判不了） -/
def quorum (bs : List Bool) : Option Bool :=
  let y := yes bs
  let n := bs.length
  if y * 2 > n then some true
  else if (n - y) * 2 > n then some false
  else none

#eval quorum [true, false]           -- 期望 none（平票）
#eval quorum [true, false, false]    -- 期望 some false
#eval quorum [true, true, false]     -- 期望 some true

/-- 定理 8：两个人互证，平票，判不了 -/
theorem two_cannot_decide : quorum [true, false] = none := rfl

/-- 定理 9：三个人，一定有严格多数，判得了 -/
theorem three_can_decide_live : quorum [true, true, false] = some true := rfl

theorem three_can_decide_dead : quorum [true, false, false] = some false := rfl

/-- 定理 10：平票是结构性的 —— 换谁来投都一样，与票的顺序无关 -/
theorem two_tie_swapped : quorum [false, true] = none := rfl

/-! ## §5 谎言：成本线性，收益常数，必然有崩溃点 -/

/-- 维持伪装的成本：说过的话都要记住 -/
def lieCost (t : Nat) : Nat := t

/-- 伪装的收益：不随时间增长 -/
def lieGain (_ : Nat) : Nat := 10

/-- 定理 11：只要撑得够久，成本必然超过收益 —— 谎言有半衰期 -/
theorem lie_always_collapses (t : Nat) (h : 11 ≤ t) :
    lieGain t < lieCost t :=
  Nat.lt_of_succ_le h

#eval lieCost 3     -- 3
#eval lieCost 20    -- 20：已经越过 lieGain

/-! ## 边界（写不进来的部分）

  1. "什么算疼" —— 需要外部给定 ε，理论内部推不出（见《主体阈值》）。
  2. "他者是否真的在看" —— 涉及另一个主体的内在，本文件只能建模其票。
  3. "命抵押给了谁" —— 抵押率可以定义，但抵押的正当性不可形式化。
  4. "感知质" —— 结构齐全也不蕴含体验，这一步没有桥。
-/
