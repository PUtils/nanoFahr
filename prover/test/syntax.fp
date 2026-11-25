// The examples of docs/design/prover.md, in the grammar of grammar.md. They are parsed and printed, not elaborated: they use
// sets, arrays and a program, which the elaborator does not take yet.
import machine;

// The live cells of a board: the positions holding something other than 0.
spec set<(num, num)> live_set(u8[H][W] board) {
    return { (y, x) | y < H and x < W and board[y][x] != 0 };
}

spec num live_cells(u8[H][W] board) {
    return size(live_set(board));
}

example { assert live_cells(zero_board) == 0; }
example { assert live_cells(full_board) == H * W; }
example { assert live_cells(glider_board) == 5; }

spec bool writable(word64 k, word64 r, word64 m, word64 h, word64 p, word64 a) {
    return a in control_block(k)
        or exists num i where i < 16 and a == r + to_word(i) * 8;
}

theorem not_writable_means_not_a_register(word64 k, word64 r, word64 m, word64 h, word64 p, word64 a, num i)
    requires not writable(k, r, m, h, p, a)
    requires i < 16
    ensures  a != r + to_word(i) * 8
{
    if (a == r + to_word(i) * 8) {
        have writable(k, r, m, h, p, a)    by writable, with i;
        contradiction;                     // with the first requires
    }
}

theorem live_cells_at_most_all_cells(u8[H][W] board)
    ensures live_cells(board) <= H * W
{
    let all = { (y, x) | y < H and x < W };
    have live_set(board) subset all    by live_set;
    have size(all) == H * W;
    size_of_subset(live_set(board), all);
}

i64 count(read u8[H][W] board)
    ensures result == to_i64(live_cells(board))
{
    i64 live = 0;
    for (i64 y = 0; y < H; y++)
        invariant live == to_i64(live_before(board, y, 0))
    {
        for (i64 x = 0; x < W; x++)
            invariant live == to_i64(live_before(board, y, x))
        {
            if (board[y][x] != 0) {
                live++;    // cannot wrap: live_before(board, y, x) < H * W, by live_cells_at_most_all_cells
            }
        }
    }
    return live;
}

i64 sum_to(i64 n)
    requires 0 <= n
    ensures  result == n * (n + 1) / 2
{
    i64 total = 0;
    i64 i = 0;
    while (i < n)
        invariant total == i * (i + 1) / 2
        invariant i <= n
        decreases n - i
    {
        i += 1;
        total += i;
    }
    return total;
}

theorem fuel_bounds_run(state s, num fuel)
    decreases fuel
    ensures steps(run(s, fuel)) <= fuel
{
    match (fuel) {
        0 => { have run(s, 0) == s    by run; }
        n + 1 => {
            fuel_bounds_run(step(s), n);   // the hypothesis, for one fuel less
            have steps(run(s, n + 1)) == steps(run(step(s), n)) + 1    by run;
        }
    }
}

spec num depth(list<num> xs) {
    let n = length(xs);
    return if (n == 0) 0 else n + 1;
}

spec bool all_small(fn(num) -> num f, (num, bool) pair) {
    return forall num i, num j where i < j implies f(i) < f(j) and second(pair);
}

spec num pick(option<num> o) {
    return let (a, b) = (1, 2) in match (o) { None => a, Some(x) => x + b };
}

theorem lambda_example(num a)
    ensures (fn (num x) => x + 1)(a) == a + 1
{
    by simplify();
}
// A trailing comment, which belongs to nothing.
