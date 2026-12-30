-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 Lemon4ksan

-- Handwritten `#guard` checks over `HissTests.Gen.GlobalState`: what
-- `goose run` prints for tests/fixtures/global_state.goose. Each function
-- takes the globals it uses after its own parameters and gives back those
-- it writes after its results; `main` starts each aggregate from the
-- globals' initial values (`counter'init`, ...), which its `reset_all`
-- restores, so these start there too.
import HissTests.Gen.GlobalState

namespace HissTests.GlobalStateProps

open HissTests.Gen.GlobalState

-- A scalar read and written through calls, an operand read before a call
-- that writes it, an assignment and a compound assignment of a call's
-- result (goose run: `counters 12003011001201 2`).
#guard let r := counters counter'init calls'init total'init gp'init mode'init small'init unset'init
  r.1 == 12003011001201 && r.2.1 == 2

-- A struct's fields, in place and through a mutable parameter (goose run:
-- `places 6040610146114 61 14 1`).
#guard let r := places counter'init calls'init total'init gp'init mode'init small'init unset'init
  r.1 == 6040610146114 && r.2.2.2.2.1 == ({ x := 61, y := 14 } : Pt) && r.2.2.1 == 1

-- Loops, a guard, a `defer`, recursion, several results (goose run:
-- `flow 4112054914280910382 114 76`).
#guard let r := flow counter'init calls'init total'init gp'init mode'init small'init unset'init
  r.1 == 4112054914280910382 && r.2.2.1 == 114 && r.2.2.2.1 == 76

-- An enum, a `u8` that wraps, a global only read (`fast`, a parameter of
-- `kinds` given nothing back), a default naming a global, a global without
-- an initializer (goose run: `kinds 210040705 4 2`).
#guard let r := kinds counter'init calls'init total'init gp'init mode'init fast'init small'init unset'init
  r.1 == 210040705 && r.2.2.2.2.2.2.1 == 4 && mode_num r.2.2.2.2.2.1 == 2

end HissTests.GlobalStateProps
