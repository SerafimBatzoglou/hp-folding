// paper_checks.py compiles this driver after the definitions from
// mobile_cover.cpp, replacing the replay's main function in memory.
using namespace mobile;

vector<string> words(const Node& node) {
    if (!node.length) return {""};
    vector<string> result;
    for (auto [k,t] : node.links)
        for (auto s : words(*t)) result.push_back("0SL"[k] + s);
    sort(result.begin(), result.end());
    return result;
}

int main() {
    Graph g;
    size_t offers = 0;
    for (const auto& row : g.edges) for (const auto& v : row) offers += v.size();
    assert(offers == 247036 && g.cls[0] == 0);
    Values empty;
    for (bool ok : g.final) empty.push_back(ok ? 0 : missing);
    vector<Layer> layers(7);
    layers[0].push_back(make_unique<Node>(Node{std::move(empty),true,0,{}}));
    for (int n = 1; n <= 6; ++n) {
        layers[n] = extend(g,layers[n-1]);
        validate(g,layers[n-1],layers[n],n);
    }
    bool merged = false, joined = false;
    for (auto& x : layers[3])
        merged |= words(*x) == vector<string>{"L00","L0L","L0S"};
    for (auto& x : layers[6]) {
        auto w = words(*x);
        if (!binary_search(w.begin(),w.end(),"0L00SS")) continue;
        assert(w.size() == 25 && x->links.size() == 9);
        assert(!x->positive && x->v[0] == 0);
        for (auto [k,t] : x->links) {
            if (k != 0 || words(*t) != vector<string>{"L00LS","L00SS"}) continue;
            assert(t->positive && charge(k,*t) == 3 && t->v[1] == 10);
            for (auto e : g.physical[0][0])
                if (g.cls[e.to] == 1 && g.moves[0][e.action].q == steps[0]
                    && e.value == 0) joined = true;
        }
    }
    assert(merged && joined);
    cout << offers << " offers. Layer 3 merge and layer 6 join verified.\n";
}
